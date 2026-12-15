// Independent certificate for the five compact inequalities in
// dyadic-finiteness.tex, Appendix B. Input from computations/*.txt only.
// Run clang++ -O3 -std=c++17 -ftrapv verification/uniform_inequalities_crosscheck.cpp -o tmp/verify_five
// Run tmp/verify_five from the project directory, without arguments for all charts.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using I = std::int64_t;
using Big = __int128;
using std::min;
using std::max;
using std::vector;
constexpr int P=36, R=22, L=11;
constexpr I D=I(1)<<P;  // function values and shape bounds
constexpr int S=1<<R;   // geometry
constexpr int N=1<<L;   // piecewise affine tables
constexpr int G=S/N;
constexpr I mil=1000000;
static_assert((I(-3)>>1)==-2,"arithmetic shift");
constexpr int lengths[]={20,20,12,12,12};
constexpr int nbin[]={2048,512,256,256,256};
constexpr int energy[]={970,2720,1110,2130,2620};
constexpr int mainLog[]={4210,7170,4760,3060,2200};

I down(Big a,Big b){
    assert(b>0);
    Big t=a/b;
    t-= (a<t*b);
    assert(t>-(I(1)<<58) && t<(I(1)<<58));
    return I(t);
}
I up(Big a,Big b){return -down(-a,b);}
I sq(int a){return I(a)*a;}
I sqrtD(Big n){
    assert(n>=0);
    I r=I(std::sqrt(double(n)));
    while(Big(r)*r>n)--r;
    while(Big(r+1)*(r+1)<=n)++r;
    return r;
}
int sqrtS(I n){
    if(n<=0)return 0;
    int r=int(std::sqrt(double(n)));
    while(sq(r)>n)--r;
    while(sq(r+1)<=n)++r;
    return r;
}

// Logarithm on [1,2] via -log(1-p), p<=1/2. Rounded upwards.
// Remainder after term 36 <= 2^-36/37. Lower bound for log 2
// obtained separately via exact floors of 1/(k 2^k).
constexpr int bits=16;
constexpr int B=1<<bits;
I units[B+1],low2;
void initlog(){
    low2=0;
    for(int k=1;k<=36;k++)low2+=D/(I(k)<<k);
    for(int j=0;j<=B;j++){
        I p=up(I(j)*D,B+j),t=0;
        for(int k=36;k;k--)t=up(Big(p)*(t+(D+k-1)/k),D);
        units[j]=t+1;
    }
}
I logupper(I x){
    assert(x>0);
    int k=63-__builtin_clzll(x);
    I r=I(1)<<k;
    int j=(k>=bits ? int((x-r+(r>>bits)-1)>>(k-bits)) : int((x-r)<<(bits-k)));
    assert(0<=j && j<=B);
    return units[j]+(k-P)*(k<P?low2:units[B]);
}

struct Span{
    int l,h;
    Span(int a=0,int b=0):l(a),h(b){assert(l<=h);}
    Span half()const{return {l>>1,(h+1)>>1};}
};
Span operator+(Span a,Span b){return {a.l+b.l,a.h+b.h};}
Span operator-(Span a,Span b){return {a.l-b.h,a.h-b.l};}
struct Interval{
    I l,h;
    Interval(I a=0,I b=0):l(a),h(b){assert(l<=h);}
    Interval square()const{
        I a=max(I(0),max(l,-h)),b=max(-l,h);
        return {down(Big(a)*a,D),up(Big(b)*b,D)};
    }
};
Interval operator+(Interval a,Interval b){return {a.l+b.l,a.h+b.h};}
Interval operator-(Interval a,Interval b){return {a.l-b.h,a.h-b.l};}

struct Row{
    int g[40], coeff[5][20];
    void read(std::istream& in,int j){
        int k=-1;
        in>>k;
        assert(k==j);
        for(auto& v:g){in>>v;assert(in && std::abs(v)<=262000);}
        for(int mode=0;mode<5;mode++){
            for(int l=0;l<lengths[mode];l++){
                auto& v=coeff[mode][l];in>>v;assert(in && std::abs(v)<=mil);
            }
        }
    }
    // Return g(t) multiplied by 8*S^2*10^6. Values are exact at mesh points.
    Big spline(int t)const{
        I v=min(39*S,16*std::abs(t));
        int j=int((v+S/2)/S);
        I r=v-I(j)*S;
        I a=g[j],b=g[j>0?j-1:1],c=g[j<39?j+1:38];
        return Big(a)*(6*sq(S)-8*r*r)+Big(b)*(S-2*r)*(S-2*r)+Big(c)*(S+2*r)*(S+2*r);
    }
    static constexpr Big denG=Big(8)*S*S*mil;
    // At fixed signed shift between l and h, linear interpolation of g is
    // an upper bound up to 269*width^2/8 since |g''|<=269 a.e.
    I gupper(int l,int h)const{
        assert(l<=h);
        Big val=max(spline(l),spline(h))+Big(269)*mil*sq(h-l);
        return min(up(val*D,denG),up(262*D,1000));
    }
    vector<I> circle(int mode) const {
        const int* g=coeff[mode];
        I curvature=2*mil,weight=energy[mode];
        Big heft=0;
        for(int j=1;j<=lengths[mode];j++){
            I v=std::abs(g[j-1]);
            curvature+=(8*j+4)*v;
            heft+=(v*(v+2*mil)+j-1)/j;
        }
        assert(heft<3*mil*mil);
        I error=up(Big(D)*curvature*weight,Big(8)*N*N*mil*1000);
        vector<I> out(8*N+1);
        for(int i=0;i<=8*N;i++){
            // Repeated complex multiplication at theta=2 atan(i/N).
            // Each component of the base and each product is truncated
            // toward zero, hence the j-th power has norm error < 5*j/D.
            I c=I(Big(D)*(sq(N)-sq(i))/(sq(N)+sq(i)));
            I s=I(Big(D)*2*i*N/(sq(N)+sq(i)));
            I x=D,y=0;
            I sum=logupper((sq(N)+sq(i))*(D/(2*N*N)));
            for(int j=1;j<=lengths[mode];j++){
                I xx=I((Big(c)*x-Big(s)*y)/D);
                I yy=I((Big(s)*x+Big(c)*y)/D);
                x=xx;y=yy;
                I v=g[j-1];
                sum+=up(Big(v)*(v*D-2*mil*x),mil*mil*j)+10;
            }
            out[i]=down(-Big(weight)*sum,1000)-error;
        }
        return out;
    }
};

// Table of lower piecewise linear bounds with range minimum queries.
struct Grid{
    vector<I> y;
    vector<vector<I>> blocks;
    void clear(int length=8){y.assign(length*N+1,0);}
    void subtractLog(int num,int den,Interval center){
        // Enclose |t^2-p| by two affine majorants on [a,b] and
        // their interpolated maximum. On the positive branch use
        // the exact chord. On the negative branch use the tangent
        // to -t^2 at (a+b)/2. Then linearize -log at the mid-value.
        assert(center.l>=0 && num>0 && den>0);
        constexpr I extra=D/(4*N*N);
        auto endpoint=[&](I z){return max(z-center.l,center.h-z+extra);};
        I u=endpoint(0),prev=(I(1)<<54);
        for(int i=1;i<int(y.size());i++){
            I v=endpoint(sq(i)*(D/(N*N)));
            I p=logupper((u+v+1)/2);
            I a=down(Big(v-u)*D,u+v);
            I b=down(Big(u-v)*D,u+v);
            y[i-1]+=min(prev,down(Big(num)*(a-p),den));
            prev=down(Big(num)*(b-p),den);
            u=v;
        }
        y.back()+=prev;
    }
    void finish(){
        for(I t:y)assert(-(I(1)<<50)<t && t<(I(1)<<50));
        blocks.clear();
        for(int d=1;2*d<=int(y.size());d*=2){
            auto& prev=d>1?blocks.back():y;
            vector<I> next(y.size()+1-2*d);
            for(int i=0;i<int(next.size());i++)next[i]=min(prev[i],prev[i+d]);
            blocks.push_back(std::move(next));
        }
    }
    I at(int t)const{
        int i=t/G,j=t%G;
        if(!j)return y[i];
        return y[i]+(((y[i+1]-y[i])*j)>>(R-L));
    }
    I operator()(Span v)const{
        int lim=(int(y.size())-1)*G;
        int a=min(lim,max(0,max(v.l,-v.h))),b=min(lim,max(v.h,-v.l));
        int i=(a+G-1)/G,j=b/G;
        I r=min(at(a),at(b));
        if(i<j){
            int k=31-__builtin_clz(j-i+1);
            auto& q=blocks[k-1];
            return min(r,min(q[i],q[j+1-(1<<k)]));
        }
        return i==j?min(r,y[i]):r;
    }
};

struct Audit{
    const Row& row;
    int mode;
    Span a,h;
    Grid X,Y,Q,E,W,Rpair;
    I goal;
    long long boxes=0;
    int depth=0;
    bool tri;
    Audit(const Row& r,int z,int i,int bound,const vector<I>& penalties)
        :row(r),mode(z),goal(up(I(bound)*D,mil)),tri(z>=3){
        const int count=nbin[mode];
        a=Span(i*(S/count),(i+1)*(S/count));
        Interval ai(I(a.l)*(D/S),I(a.h)*(D/S));
        Interval a2=ai.square();
        Interval h2((D-a2.h)/2,(D-a2.l)/2);
        Interval hi(sqrtD(Big(h2.l)*D),sqrtD(Big(h2.h)*D)+1);
        h=Span(int(hi.l/(D/S)),int((hi.h+D/S-1)/(D/S)));
        Interval ah(down(Big(ai.l)*hi.l,D),up(Big(ai.h)*hi.h,D));
        Interval aHalf(ai.l/2,ai.h/2);
        Interval aQuarter(a2.l/4,a2.h/4);
        Interval hHalf(h2.l/2,h2.h/2);
        assert(a2.l%4==0 && a2.h%4==0 && h2.l%2==0 && h2.h%2==0);
        // M(t)=32921/(2000*(5-h^2)) is increasing as a function of h^2.
        auto kinetic=[&](I v,int den){
            I H=v<0?h2.h:h2.l;
            return down(Big(32921)*v*D,Big(2000)*den*(5*D-H));
        };
        X.clear(5);
        Q.clear();
        if(mode<2 || mode==3)Y.clear(6);
        if(tri)W.clear(6);
        if(mode>=2)E.y=penalties;
        constexpr I err=D/(8*N*N);
        for(int k=0;k<=8*N;k++){
            I t2=sq(k)*(D/(N*N));
            int t=k*G;
            if(k<=5*N){
                if(mode==1)X.y[k]=kinetic(t2,1)-8*err;
                else{
                    I v=mode==3?t2-D:t2-D+h2.l;
                    X.y[k]=kinetic(v,2)+down(row.spline(t)*D,Row::denG)-273*err;
                }
            }
            if(mode<2)Q.y[k]=penalties[k];
            if(mode==0 || mode==2 || mode==4){
                I v=row.gupper(t+a.l/2,t+a.h/2)+row.gupper(t-a.h/2,t-a.l/2);
                Q.y[k]+=down(-v,2)-269*err;
            }
            if(k<=6*N && tri){
                if(mode==3){
                    Y.y[k]=down(-row.spline(t)*D,2*Row::denG)-135*err;
                    W.y[k]=kinetic(t2,2)-4*err;
                }else{
                    // Concave function of W, so no chord error.
                    W.y[k]=down(Big(35)*(kinetic(-t2,1)+D*176/100),1000);
                }
            }
        }
        Q.subtractLog(mainLog[mode],2000,aQuarter);
        if(mode<2){
            const int aY[2]={10,4},aA[2]={126,9},aPair[2]={600,520};
            const int aR[2]={166,212},aV[2]={52,18};
            Q.subtractLog(aPair[mode],4000,(aHalf-hi).square());
            Q.subtractLog(aPair[mode],4000,(aHalf+hi).square());
            Q.subtractLog(aA[mode],2000,Interval(5*aQuarter.l,5*aQuarter.h));
            if(!mode)Q.subtractLog(135,2000,aQuarter+h2);
            Y.subtractLog(aY[mode],4000,Interval());
            // Group opposite signs r=+/-b - h^2/2, b=(aX +/- YZ)/2.
            Rpair.clear(9);
            Rpair.subtractLog(aR[mode],8000,(hHalf-ah).square());
            Rpair.subtractLog(aR[mode],8000,(hHalf+ah).square());
            Rpair.subtractLog(aV[mode],4000,(hHalf-a2).square());
            Rpair.finish();
        }
        if(tri){
            W.subtractLog(mode==3?1045:334,2000,Interval());
            W.subtractLog(mode==3?345:22,1000,h2);
            W.subtractLog(mode==3?272:40,1000,a2);
            W.finish();
        }
        if(mode<2 || mode==3)Y.finish();
        X.finish();Q.finish();
        if(mode>=2)E.finish();
    }

    // U=(Y+Z)/2, V=(Y-Z)/2. Assume Y>=Z>=0, hence U>=V.
    // 2(U^2+V^2)+W^2 = 1+X^2.
    I evaluate(Span x,Span u,Span v,Span w)const{
        I out=8*X(x);
        if(mode<2 || mode==3){
            out+=8*(Y(u+v)+Y(u-v));
            if(mode<2){
                Span yz(int(max(I(0),sq(u.l)-sq(v.h))/S),
                        int((sq(u.h)-sq(v.l)+S-1)/S));
                Span ax(int(I(a.l)*x.l/S),int((I(a.h)*x.h+S-1)/S));
                out+=8*(Rpair((ax+yz).half())+Rpair((ax-yz).half()));
            }
        }
        if(tri)out+=8*W(w);
        Span b=x.half(),w2=w.half();
        for(auto t:{b+u,b-u,b+v,b-v}){
            if(mode<2)out+=2*Q(t);
            else out+=2*E(t)+Q(t+w2)+Q(t-w2);
        }
        return out;
    }
    void node(int xx,int vv,int q,int size,int step,bool largestW){
        Span x(xx,xx+size),v(vv,vv+size),u,w;
        if(largestW){
            // q bounds U. W>=U>=V.
            if(q+size<vv)return;
            u=Span(max(vv,q),q+size);
            v.h=min(v.h,u.h);
            I low=sq(S)+sq(x.l)-2*(sq(u.h)+sq(v.h));
            I high=sq(S)+sq(x.h)-2*(sq(u.l)+sq(v.l));
            if(high<sq(u.l))return;
            w=Span(max(u.l,sqrtS(low)),sqrtS(high)+1);
        }else{
            w=tri?Span(q,q+size):(mode==2?h:Span());
            // In the three-variable case assume U>=W. At fixed W no
            // comparison of W and U is imposed.
            int minU=tri?max(vv,w.l):vv;
            I low=sq(S)+sq(x.l)-sq(w.h)-2*sq(v.h);
            I high=sq(S)+sq(x.h)-sq(w.l)-2*sq(v.l);
            if(high<2*sq(minU))return;
            u=Span(max(minU,sqrtS(low/2)),sqrtS(high/2)+1);
            v.h=min(v.h,u.h);
            if(tri)w.h=min(w.h,u.h);
        }
        ++boxes;
        I t=evaluate(x,u,v,w);
        if(t>=8*goal){
            depth=max(depth,step);
            return;
        }
        if(step>=19){
            std::cerr<<"Unresolved mode "<<mode<<" row "<<a.l<<" X,V,q "<<xx<<' '<<vv<<' '<<q
                     <<" W largest "<<largestW<<" lower "<<t/(8.0*D)<<" goal "<<goal/double(D)<<"\n";
            std::abort();
        }
        int z=size/2;
        for(int x0:{xx,xx+z})for(int v0:{vv,vv+z}){
            node(x0,v0,q,z,step+1,largestW);
            if(tri)node(x0,v0,q+z,z,step+1,largestW);
        }
    }
    void run(){
        for(int x=0;x<5;x++)for(int v=0;v<3;v++){
            if(!tri)node(x*S,v*S,0,S,0,false);
            else for(int i=0;i<3;i++)for(bool lw:{false,true})
                node(x*S,v*S,i*S,S,0,lw);
        }
    }
};

int main(int argc,char** argv){
    initlog();
    std::ifstream charts("computations/uniform_charts.txt"),cuts("computations/uniform_bounds.txt");
    int n=-1;
    charts>>n;
    assert(n==256);
    std::array<Row,256> rows{};
    for(int j=0;j<256;j++)rows[j].read(charts,j);
    std::string extra;
    assert(!(charts>>extra));
    int modeOnly=argc>1?std::atoi(argv[1]):-1;
    int step=argc>2?std::atoi(argv[2]):1;
    assert(step>=1);
    for(int m=0;m<5;m++){
        int id=-1,bins=-1;
        cuts>>id>>bins;
        assert(cuts && id==m && bins==nbin[m]);
        int last=-1,coverage=0,depth=0;
        long long count=0;
        vector<I> penalties;
        for(int i=0;i<bins;i++){
            int d=-1;
            cuts>>d;
            assert(cuts && d>0 && d<(m==1?10000000:5000000));
            if((modeOnly>=0 && modeOnly!=m)||i%step)continue;
            int r=i*256/bins;
            if(last!=r){penalties=rows[r].circle(m);last=r;}
            Audit proof(rows[r],m,i,d,penalties);
            proof.run();
            ++coverage;
            count+=proof.boxes;
            depth=max(depth,proof.depth);
        }
        if(coverage)std::cout<<"Mode "<<m<<", intervals "<<coverage<<", cells "<<count<<", depth "<<depth<<std::endl;
        if(argc==1)assert(coverage==bins);
    }
    assert(!(cuts>>extra));
}
