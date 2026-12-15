// Uniform drift and baseline certificates for all preimage depths at least 3.
// See dyadic-finiteness.tex, Appendix B. Run from the project root.
// Compile with -std=c++17 -O3 -ftrapv and assertions enabled.
// Interval arithmetic uses integer endpoints in units of 2^-36.
// The square root in floorroot provides only a seed, checked by integers.
#ifdef NDEBUG
#error "Assertions required for this certificate"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
using std::min;
using std::max;
using Z = int64_t;
static_assert((Z(-3)>>1)==Z(-2), "arithmetic shifts required");
using ZZ = __int128;
constexpr int P=36;
constexpr Z U=Z(1)<<P;
constexpr Z LIMIT=Z(1)<<61;
Z ck(ZZ a) { assert(-LIMIT<a && a<LIMIT); return Z(a); }
Z floordiv(ZZ a,Z b) { assert(b>0); return ck(a<0 ? -((-a+b-1)/b) : a/b); }
Z ceildiv(ZZ a,Z b) { return -floordiv(-a,b); }
Z floorprod(ZZ p) { return ck(p<0 ? -((-p+U-1)/U) : p/U); }
Z ceilprod(ZZ p) { return -floorprod(-p); }
struct I {
    Z l,h;
    I(int a=0):l(ck(ZZ(a)*U)),h(l) {}
    I(Z a,Z b):l(a),h(b) { assert(a<=b && -LIMIT<a && b<LIMIT); }
};
I pt(Z a) { return I(a,a); }
I rat(Z a,Z b) {return I(floordiv(ZZ(a)*U,b),ceildiv(ZZ(a)*U,b));}
I operator+(I a,I b){return I(a.l+b.l,a.h+b.h);}
I operator-(I a,I b){return I(a.l-b.h,a.h-b.l);}
I operator-(I a){return I(-a.h,-a.l);}
I operator*(I a,I b) {
    ZZ ll=ZZ(a.l)*b.l, lh=ZZ(a.l)*b.h, hl=ZZ(a.h)*b.l, hh=ZZ(a.h)*b.h;
    return I(floorprod(min(min(ll,lh),min(hl,hh))),ceilprod(max(max(ll,lh),max(hl,hh))));
}
I operator/(I a,int b) {return I(floordiv(a.l,b),ceildiv(a.h,b));}
I inv(I a){
    assert(a.l>0||a.h<0);
    if(a.h<0)return -inv(-a);
    return I(floordiv(ZZ(U)*U,a.h),ceildiv(ZZ(U)*U,a.l));
}
I operator/(I a,I b){return a*inv(b);}
I ab(I a) {return I(max(Z(0),max(a.l,-a.h)),max(a.h,-a.l));}
I sq(I a){I u=ab(a);return I(floorprod(ZZ(u.l)*u.l),ceilprod(ZZ(u.h)*u.h));}
I upper(I a){return pt(a.h);}
I negerr(I a){assert(a.h>=0);return pt(-a.h);}
Z isq(Z x) {
    assert(x>=0);
    ZZ a=ZZ(x)*U;
    if(!a)return 0;
    ZZ t=ZZ(1)<<((P+64-__builtin_clzll(x)+1)/2);
    for(;;){ZZ s=(t+a/t)/2;if(s>=t)break;t=s;}
    assert(t*t<=a && a<(t+1)*(t+1));return ck(t);
}
// log(v), 1<=v<=2, via 9 terms of 2 atanh((v-1)/(v+1)).
// Remainder <= 18/(8*19*3^19) < 8*2^-36.
I logunit(I v) {
    assert(U<=v.l && v.h<=2*U);
    I s=(v-1)/(v+1),r=sq(s),a=rat(1,17);
    for(int j=15;j>=1;j-=2)a=rat(1,j)+a*r;
    return 2*s*a+I(0,8);
}
I lg(Z x) {
    assert(x>0);
    static const I ln2=logunit(2);
    int d=63-__builtin_clzll(x)-P;
    I v=(d>=0)?rat(x,U<<d):pt(x<<(-d));
    return logunit(v)+d*ln2;
}
#include <cmath>
#include <fstream>
#include <string>
#include <vector>
using std::vector;
constexpr int logM=15, MANT=1<<logM;
Z ln2lo,ln2hi,logtab[MANT+1];
void initlog(){
    auto l=lg(2*U);ln2lo=l.l;ln2hi=l.h;
    for(int i=0;i<=MANT;++i)logtab[i]=lg(U+(Z(i)<<(P-logM))).h;
}
Z up(Z x){
    if(x<=0)x=1;
    int j=63-__builtin_clzll(x), d=j-P;
    int i=j>=logM?1+int((x-1)>>(j-logM)):int(x<<(logM-j));
    assert(i>=MANT&&i<=2*MANT);
    return logtab[i-MANT]+d*(d<0?ln2lo:ln2hi);
}
I m(int x){return rat(x,1000000);}
I root(I x){return I(isq(max(Z(0),x.l)),isq(max(Z(0),x.h))+1);}
constexpr int L=11,N=1<<L,NN=8*N,R=21,S=1<<R,H=1<<(R-L);
using Arr=std::array<int,40>;
constexpr int K[5]={20,20,12,12,12};
constexpr int E[5]={970,2720,1110,2130,2620},Cp[5]={4210,7170,4760,3060,2200};
constexpr int alphaY[2]={10,4},alphaA[2]={126,9},alphaS[2]={135,0},alphaPair[2]={600,520},alphaR[2]={166,212},alphaV[2]={52,18};
constexpr int alphaW[2][3]={{1045,345,272},{334,22,40}};
struct Record{
    int idx;
    Arr g;
    int gamma[5][20];
    void read(std::istream& is,int j){
        is>>idx;assert(idx==j);
        for(auto& v:g){is>>v;assert(std::abs(v)<=262000);}
        for(int m=0;m<5;m++){
            for(int k=0;k<K[m];k++){is>>gamma[m][k];assert(std::abs(gamma[m][k])<=1000000);}
        }
        assert(is.good());
    }
};
struct Range{
    int lo,hi;
    Range(int a=0,int b=0):lo(a),hi(b){assert(a<=b);}
};
Range operator+(Range a,Range b){return Range(a.lo+b.lo,a.hi+b.hi);}
Range operator-(Range a,Range b){return Range(a.lo-b.hi,a.hi-b.lo);}
Range sign(int s,Range a){return s==1?a:Range(-a.hi,-a.lo);}
Range half(Range a){return Range((a.lo-1)/2,(a.hi+1)/2);}
Range positive(Range a){return Range(max(0,max(a.lo,-a.hi)),max(a.hi,-a.lo));}
Range conv(I a){return Range(int(a.l>>(P-R)),int((a.h+(1<<(P-R))-1)>>(P-R)));}
I toI(Range a){return I(Z(a.lo)*(U/S),Z(a.hi)*(U/S));}
// Bound a scalar function below by linear interpolation.
struct Table{
    vector<Z> v;
    vector<vector<Z>> rm;
    void start(){v.resize(NN+1);}
    // Add -A log |t^2 - p|, p in an interval. The chord of the
    // upper endpoint distances plus one quarter of the squared mesh
    // width bounds the absolute value from above. Linearize minus log.
    void addlog(I A,I p){
        assert(A.l>=0);
        Z q=ab(p).h,prev=LIMIT;
        for(int k=0;k<NN;k++){
            Z r=ab(pt(Z(k+1)*(k+1)*(U/N/N))-p).h;
            Z l=q+U/N/N/4,h=r+U/N/N/4;
            I a=-pt(up((l+h+1)/2));
            I b=rat(h-l,h+l);
            v[k]+=min(prev,(A*(a+b)).l);
            prev=(A*(a-b)).l;
            q=r;
        }
        v[NN]+=prev;
    }
    void finish(I err){
        for(auto& x:v)x-=err.h;
        rm.clear();rm.push_back(v);
        for(int d=1;2*d<=NN+1;d*=2){
            vector<Z> a(NN+2-2*d);
            for(int j=0;j<int(a.size());j++)a[j]=min(rm.back()[j],rm.back()[j+d]);
            rm.push_back(std::move(a));
        }
    }
    Z point(int x)const{
        int k=x/H;
        if(k==NN)return v[NN];
        int t=x%H;
        return v[k]+(((v[k+1]-v[k])*t)>>(R-L));
    }
    Z operator()(Range a)const{
        a=positive(a);
        // Every feasible argument has absolute value below eight.
        a.lo=min(a.lo,8*S);a.hi=min(a.hi,8*S);
        int l=(a.lo+H-1)/H,r=a.hi/H;
        Z g=min(point(a.lo),point(a.hi));
        if(l<=r){
            int j=31-__builtin_clz(r-l+1);
            g=min(g,min(rm[j][l],rm[j][r+1-(1<<j)]));
        }
        return g;
    }
};
I clip(I a){return I(max(a.l,-U),min(a.h,U));}
struct Model{
    const Record& r;
    int mode;
    I a,h,M,E0;
    Range W;
    I G[40],gamma[20];
    Table X,Y,Q,F,V;
    bool binary,drift;
    I gm(int j)const{return G[j<0?-j:j>39?78-j:j];}
    I g(I t)const{
        // Lower and upper Taylor bounds from the mid-point.
        t=ab(t)*16;
        if(t.l>39*U)return (3*G[39]+G[38])/4;
        Z b=min(Z(39)*U,(t.l+t.h)/2);
        int k=int((b+U/2)/U);
        if(k>39)return I(-m(262000).h,m(262000).h);
        I u=pt(b-k*U), A=gm(k),B=gm(k-1),D=gm(k+1);
        I d=(D-B)/2,v=(D+B)/2-A;
        I f=A+v/4+u*(d+v*u);
        I z=pt(t.h-b);
        I delta=ab(d+2*v*u)*z+m(524000)*sq(z);
        Z mx=m(262000).h;
        return I(max(-mx,f.l-delta.h),min(mx,f.h+delta.h));
    }
    I energy(I t2) const{
        I x=clip(2/(1+t2)-1);
        I b[21];b[0]=1;b[1]=x;
        I sum=pt(up((U+t2.h+1)/2));
        for(int j=1;j<=K[mode];j++){
            if(j>1)b[j]=clip(j%2?2*b[j/2]*b[j/2+1]-x:2*sq(b[j/2])-1);
            I q=gamma[j-1];sum=sum+(sq(q)-2*q*b[j])/j;
        }
        return -E0*sum;
    }
    Model(const Record& rr,int z,int lo,int hi,int den):r(rr),mode(z){
        a=I(rat(lo,den).l,rat(hi,den).h);
        h=root((1-sq(a))/2);
        W=conv(h);
        M=rat(32921,10000)/(1-sq(h)/5);
        binary=z<=1;drift=z!=1;
        E0=rat(E[z],1000);
        for(int i=0;i<40;i++)G[i]=m(r.g[i]);
        I heft=0,bd=2;
        for(int j=1;j<=K[z];j++){
            I q=gamma[j-1]=m(r.gamma[z][j-1]);
            heft=heft+(sq(q)+2*ab(q))/j;
            bd=bd+(8*j+4)*ab(q);
        }
        assert(heft.h<3*U);
        X.start();Q.start();
        if(!binary)F.start();
        if(binary||z==3)Y.start();
        if(z>=3)V.start();
        I h2=sq(h),a2=sq(a);
        for(int j=0;j<=NN;j++){
            I t=pt(Z(j)*(U/N)),t2=sq(t);
            I g0=drift?g(t):I(0);
            I xx= z==1?M*t2:(M*(t2-(z==3?I(1):a2+h2))/2+g0);
            X.v[j]=xx.l;
            I eg=energy(t2);
            I q=0;
            if(z!=1&&z!=3)q=-(g(t+a/2)+g(t-a/2))/2;
            if(binary)q=q+eg;
            else F.v[j]=eg.l;
            Q.v[j]=q.l;
            if(z==3)Y.v[j]=(-g0/2).l;
            if(z==4)V.v[j]=(-rat(35,1000)*(M*t2-rat(176,100))).l;
            if(z==3)V.v[j]=(M*t2/2).l;
        }
        I invmesh=rat(1,8*N*N);
        X.finish(277*invmesh);
        Q.addlog(rat(Cp[z],2000),a2/4);
        if(binary){
            Q.addlog(rat(alphaPair[z],4000),sq(a/2+h));
            Q.addlog(rat(alphaPair[z],4000),sq(a/2-h));
            Q.addlog(rat(alphaA[z],2000),a2*5/4);
            if(alphaS[z])Q.addlog(rat(alphaS[z],2000),a2/4+h2);
            Y.addlog(rat(alphaY[z],4000),0);
            Y.finish(0);
        }
        Q.finish((269+(binary?E0*bd:I(0)))*invmesh);
        if(!binary)F.finish(E0*bd*invmesh);
        if(z==3)Y.finish(135*invmesh);
        if(z>=3){
            auto b=alphaW[z-3];
            V.addlog(rat(b[0],2000),0);
            V.addlog(rat(b[1],1000),h2);
            V.addlog(rat(b[2],1000),a2);
            V.finish(4*invmesh);
        }
    }
    Z rextra(Range x,Range y,Range z)const{
        I ax=a*toI(x),yz=toI(y)*toI(z),h2=sq(h);
        I r=sq(a*h);
        Z C1=0,C2=0;
        for(int j:{-1,1})for(int k:{-1,1}){
            I f=(j*ax+k*yz-h2)/2;
            C1+=up(ab(sq(f)-r).h);
            C2+=up(ab(f+sq(a)).h);
        }
        return (-rat(alphaR[mode],8000)*pt(C1)-rat(alphaV[mode],4000)*pt(C2)).l;
    }
    Z lower(Range x,Range y,Range z,Range w)const{
        Z s=8*X(x);
        if(binary)s+=8*(Y(y)+Y(z)+rextra(x,y,z));
        if(mode==3)s+=8*(Y(y)+Y(z));
        if(mode>=3)s+=8*V(w);
        for(int i:{1,-1})for(int j:{1,-1}){
            Range b=half(x+sign(i,y)+sign(j,z));
            if(binary)s+=2*Q(b);
            else s+=2*F(b)+Q(half(x+sign(i,y)+sign(j,z)+w))+Q(half(x+sign(i,y)+sign(j,z)-w));
        }
        return (s>>3);
    }
};


int floorroot(Z v){
    if(v<=0)return 0;
    int g=int(std::sqrt(double(v)));
    while(Z(g)*g>v)--g;
    while(Z(g+1)*(g+1)<=v)++g;
    return g;
}
Z ss(int x){return Z(x)*x;}
struct Search {
    const Model& c;
    Z target,boxes=0;
    int depth=0;
    Search(const Model& cc,int millionths):c(cc),target(m(millionths).h){}
    // Physical coordinates in units of 2^-21. Solve for the largest
    // variable output among y,z (and w in the three-coordinate cases).
    // We may assume y>=z by symmetry.
    void node(int x0,int z0,int b0,int k,int level,bool swap){
        int x1=x0+k,z1=z0+k;
        bool tri=c.mode>=3;
        Range x(x0,x1),z(z0,z1),b=tri?Range(b0,b0+k):(c.mode==2?c.W:Range());
        if(swap&&b.hi<z0)return;
        Z a=ss(x0)+ss(S)-ss(z1)-ss(b.hi),v=ss(x1)+ss(S)-ss(z0)-ss(b.lo);
        int bot=max(z0,tri?b.lo:0);
        if(v<ss(bot))return;
        Range r(max(bot,floorroot(a)),floorroot(v)+1);
        Range y=swap?b:r, w=swap?r:b;
        ++boxes;
        Z ans=c.lower(x,y,z,w);
        if(ans>=target)return;
        if(level>depth)depth=level;
        if(level>=19){
            std::cerr << "unresolved block in chart " << c.r.idx << std::endl;
            std::abort();
        }
        k/=2;
        for(int i=0;i<(tri?8:4);i++)
            node(x0+(i&1)*k,z0+(i>>1&1)*k,b0+(i>>2)*k,k,level+1,swap);
    }
    void run(){
        bool tri=c.mode>=3;
        for(int i=0;i<5;i++)for(int j=0;j<4;j++)for(int k=0;k<(tri?4:1);k++)
            for(int g=0;g<=(tri?1:0);g++)node(i*S,j*S,k*S,S,0,g);
    }
};
int main(){
    initlog();
    constexpr int count[5]={2048,512,256,256,256};
    std::ifstream charts("computations/uniform_charts.txt");
    std::ifstream cuts("computations/uniform_bounds.txt");
    int n=0; charts>>n; assert(n==256);
    vector<Record> data(n);
    for(int j=0;j<n;++j)data[j].read(charts,j);
    std::string extra;
    assert(!(charts>>extra));
    for(int z=0;z<5;++z){
        int index=-1,nb=0;
        cuts>>index>>nb;
        assert(index==z && nb==count[z]);
        int depth=0;
        Z total=0;
        for(int i=0;i<nb;i++){
            int bound=0;
            cuts>>bound;assert(cuts.good()&&bound>0&&bound<=10000000);
            Model c(data[i/(nb/n)],z,i,i+1,nb);
            Search s(c,bound);s.run();
            depth=max(depth,s.depth);
            total+=s.boxes;
        }
        std::cout<<"mode "<<z<<", intervals "<<nb<<", boxes "<<total
                 <<", maximum depth with subdivision "<<depth<<std::endl;
    }
    assert(!(cuts>>extra));
    std::cout<<"All bounds on the compact domains verified."<<std::endl;
}
