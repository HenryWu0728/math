// Exact box proof for the conditional energy inequality on t^2+3=y^2+z^2+w^2.
// Compile with assertions enabled. Every numerical enclosure uses integers.
#ifdef NDEBUG
#error "Build this certificate with assertions enabled."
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
struct Form {
    I val,grad[4];
    void add(I value,I slope,const int *a) {
        val=val+value;
        for(int i=0;i<4;++i)grad[i]=grad[i]+slope*a[i];
    }
};
constexpr int C[8][4]={
    {557,68,47,21},{-85,96,30,22},{-31,167,37,33},{381,487,367,124},
    {391,611,647,102},{153,369,447,-132},{-49,-88,-54,-421},{-607,-1241,-808,-689}};
struct Polynomial { I v,d,err,change; };
void polynomials(I w,I r,Polynomial *c) {
    I box=w+I(-r.h,r.h);
    I v=inv(sq(w)+2), u=1-4*v, d=8*w*sq(v);
    I V=inv(sq(box)+2), x=1-4*V, X=8*box*sq(V), Y=8*(2-3*sq(box))*sq(V)*V;
    for(int j=0;j<8;++j) {
        I a=rat(C[j][0]-C[j][2],1000),b=rat(C[j][1]-3*C[j][3],1000);
        I g=rat(2*C[j][2],1000),f=rat(4*C[j][3],1000);
        c[j].v=a+u*(b+u*(g+u*f));
        c[j].d=d*(b+u*(2*g+3*f*u));
        I second=(2*g+6*f*x)*sq(X)+(b+x*(2*g+3*f*x))*Y;
        c[j].err=upper(ab(second)*sq(r)/2);
        c[j].change=upper(ab(c[j].d)*r+c[j].err);
    }
}
// At a box centered at b with radius rb, add a lower affine bound for
// -log(1+b^2/4)+sum (2*c_j(w)*cos(2j atan(b/2))-c_j(w)^2)/j.
// The coefficient vector a is for 2b. The polynomial derivatives use w.
void energy(Form &out,I b,I rb,const int *a,const Polynomial *c) {
    I box=b+I(-rb.h,rb.h);
    I om=4*inv(4+sq(b)), v=2*om-1, u=b*om;
    I M=upper(4*inv(4+sq(box)));  // max absolute phase derivative
    I h=1,g=0, value=-lg((1+sq(b)/4).h)-sq(rb)/4, db=-b*om/2,dw=0;
    for(int j=1;j<=8;++j){
        I H=h*v-g*u;
        g=h*u+g*v;h=H;
        // |phase''|<=1, with cos and sin bounded by 1.
        I et=upper((sq(j*M)+j)*sq(rb)/2),dt=upper(j*M*rb);
        const Polynomial &p=c[j-1];
        I error=2*ab(p.v)*et+2*ab(h-p.v)*p.err+2*p.change*dt+sq(p.change);
        value=value+(p.v*(2*h-p.v)+negerr(error))/j;
        db=db-2*p.v*om*g;
        dw=dw+2*(h-p.v)*p.d/j;
    }
    I weight=rat(2858,4000);
    out.add(weight*value,weight*db/2,a);
    out.grad[3]=out.grad[3]+weight*dw;
}
// Tangents to -log|x| or -log|x^2-k| work on each component of the
// nonzero set. Near a root use the constant lower bound instead.
void logquad(Form &out,int j,I m,I r,int k,int numerator){
    I box=m+I(-r.h,r.h), D=sq(box)-k;
    I w=rat(numerator,1000),q=sq(m)-k;
    I l=-lg(max(Z(1),ab(D).h));
    if((D.l>0||D.h<0)&&ab(q).l>U/10000) {
        I v=-lg(ab(q).h), d=-2*m/q;
        if((v-ab(d)*r).l>l.l-2*U) {
            out.val=out.val+w*v;out.grad[j]=out.grad[j]+w*d;return;
        }
    }
    out.val=out.val+w*l;
}
void loglinear(Form &out,I x,I radius,const int *a) {
    I w=rat(3273,8000);
    if(ab(x).l>max(radius.h,U/10000))
        out.add(-w*lg(ab(x).h),-w*inv(x),a);
    else out.val=out.val-w*lg(max(Z(1),ab(x).h+radius.h));
}
long long boxes=0,leaves=0,empty=0;
int depthmax=0;
constexpr int sig[4]={1,-1,-1,-1};
bool certify(const std::array<I,4> &q,int dep) {
    I m[4],r[4];
    for(int i=0;i<4;++i){
        m[i]=pt((q[i].l+q[i].h)/2);
        r[i]=pt(max(q[i].h-m[i].l,m[i].l-q[i].l));
    }
    Form out{};
    out.val=sq(m[0]);out.grad[0]=2*m[0];
    constexpr int tab[2][3]={{28,59,35},{125,157,27}};
    for(int i=0;i<3;++i){
        logquad(out,0,m[0],r[0],i+2,tab[0][i]);
        logquad(out,3,m[3],r[3],i,tab[1][i]);
    }
    static const I ln2=logunit(2);
    out.val=out.val+rat(2*3273,1000)*ln2;
    Polynomial c[8];polynomials(m[3],r[3],c);
    I rb=(r[0]+r[1]+r[2])/2;
    for(int s:{-1,1})for(int d:{-1,1}){
        I bx=m[0]+s*m[1]+d*m[2];
        for(int e:{-1,1})for(int k:{-1,1}){
            int a[4]={1,s,d,e};
            loglinear(out,bx+e*m[3]+k,2*rb+r[3],a);
        }
        int a[4]={1,s,d,0};
        energy(out,bx/2,rb,a,c);
    }
    // Add an arbitrary multiple of the quadric to eliminate the
    // derivative along the dependent variable. Use a dyadic multiple.
    assert(m[dep].l>0);
    I lambda=pt((out.grad[dep]/(2*m[dep])).l);
    I bound=out.val+3*lambda;
    for(int i=0;i<4;++i){
        I d=sig[i]*lambda;
        bound=bound+d*sq(m[i])-ab(out.grad[i]+2*m[i]*d)*r[i];
        if(d.l<0)bound=bound+d*sq(r[i]);
    }
    return bound.l>3*U+U/256;
}
void visit(std::array<I,4> q,int dep,int depth) {
    ++boxes;depthmax=max(depth,depthmax);
    I D=sq(q[0])+3;
    for(int j=1;j<4;++j)if(j!=dep)D=D-sq(q[j]);
    Z lo=max(D.l,(U*3+sq(q[0]).l)/3);
    for(int j=1;j<4;++j)if(j!=dep)lo=max(lo,sq(q[j]).l);
    if(D.h<lo){++empty;return;}
    q[dep]=I(isq(lo),isq(D.h)+1);
    if(q[1].h<q[2].l){++empty;return;}
    for(int j=1;j<4;++j)if(j!=dep)q[j].h=min(q[j].h,q[dep].h);
    int split=-1;Z size=0;
    for(int j=0;j<4;++j)if(j!=dep&&q[j].h-q[j].l>size){
        split=j;size=q[j].h-q[j].l;
    }
    if(size<=U/4 && certify(q,dep)){++leaves;return;}
    if(depth>90||size<2){
        std::cerr<<"uncertified";
        for(I a:q)std::cerr<<" "<<a.l<<" "<<a.h;
        std::cerr<<std::endl;std::abort();
    }
    auto p=q;
    Z mid=(q[split].l+q[split].h)/2;
    p[split].h=mid;q[split].l=mid;
    visit(p,dep,depth+1);visit(q,dep,depth+1);
}
int main(){
    // t<=12, 0<=z<=y, 0<=w. The largest of y,z,w is y or w.
    for(int dep:{1,3}){
        std::array<I,4> q={I(0,12*U),I(0,13*U),I(0,13*U),I(0,13*U)};
        visit(q,dep,0);
        std::cout<<"Chart "<<dep<<": "<<boxes<<" visits, "<<leaves<<" certified, "
                 <<empty<<" empty, depth "<<depthmax<<std::endl;
    }
}
