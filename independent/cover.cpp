// Independent certificate. Use assertions, no floating point. C++17.
#ifdef NDEBUG
#error Keep arithmetic checks enabled
#endif
#include <cassert>
#include <algorithm>
#include <iostream>
#include <cstdint>
using namespace std;
using I=int64_t; using W=__int128;
constexpr I B=100000000000LL;
I narrow(W n){assert(0<=n && n<=1000000*B);return (I)n;}
I lo(I a,I b,I c=B){assert(a>=0&&b>=0&&c>0);return narrow(W(a)*b/c);}
I hi(I a,I b,I c=B){assert(a>=0&&b>=0&&c>0);return narrow((W(a)*b+c-1)/c);}
const I H=4941000*(B/1000000),E=hi(H,H),tau=hi(H-B,B,H+B);
I root(I n){ // floor sqrt(B*n)
 W a=W(B)*n;if(!a)return 0;
 I k=1;while(W(k)*k<a)k*=2;
 for(;;){I t=(k+a/k)/2;if(t>=k)break;k=t;}
 assert(W(k)*k<=a && a<W(k+1)*(k+1));return k;
}
// Forward pair upper f, lower w. d is a lower bound on E*r/(j+r)
// from a separate return. G(s) is concave on s>0.
I current(I f,I w,I d=0){
 if(!f || d>=E)return 0;
 I ans=min(f,tau);
 I t=max(I(0),root(hi(E,f))+1-root(w));
 ans=min(ans,hi(t,t,E-B));
 if(d && lo(f,lo(d,d))>=hi(E,w))
   ans=min(ans,hi(E-d,max(I(0),f-lo(w,B,d)),E-B));
 return ans;
}
I ratio(I a,I b){ // min(26,a/b) rounded down, positive numerator
 assert(a>0 && b>=0);return (26*b<=a)?26*B:lo(a,B,b);
}
I g(I z){return lo(z+B/10,z+B/10,z);}
struct Box {I l,h,b,c,v,w;}; // z, b, V
long long nodes,totals[12];int depth;
// For a strict projection certificate test the full slab 24<=exp(F)<=E.
bool projected(Box x,I p,I P,I m,I M,I U,I rev,I J){
 auto [l,h,b,c,v,w]=x;
 if(l<B/20||h>9*B/100||b<88*B/100||c>95*B/100||v<65*B/100||w>82*B/100
    ||lo(b,b)<M||2*rev+16*B/100>p||2*J+16*B/100>p||p-w<=M)return false;
 I dl=lo(b,p-w-M,M),du=hi(c,P-v-m,m); // L0-b
 if(dl<=B/1000)return false;
 I S=lo(B-w,B+lo(b-w,B,du),B-b);
 I T=hi(B-v,B+hi(c-v,B,dl),B-c);
 if(S<=B||T>=7*B||lo(b,lo(S,S))<=hi(E,w))return false;
 // K=(b-EV/sigma^2)/(E-1) * (1-V)(b-V)/[(1-b)(L0-b)^2].
 I K=hi(c-lo(24*B,v,hi(T,T)),B,23*B);
 K=hi(K,hi(B-v,c-v,B-c),lo(dl,dl));
 if(hi(hi(4*K,c,m),hi(U,tau),p)>95*B/100)return false;
 // direct rejection at E=24 by G_0, no near-double polynomial test required
 return 2*hi(24*B-S,c-lo(v,B,T),23*B)<p;
}
int decide(Box x){
 auto [l,h,b,c,v,w]=x;
 I p=12*B/10+l,P=12*B/10+h;
 if(p>2*tau)return 1;
 I d=2*tau-p;
 I m=g(clamp(B/10,l,h)),M=max(g(h),g(l))+1;
 I r=max(b,v);
 for(int rep=0;rep<80;rep++){
   I den=max(c+d,hi(c,B,B-d));
   if(!den || hi(2*tau,den)<m)return 2; // n < 2 tau
   I A=lo(m,B,den)-d;
   bool improved=lo(b,b)>=M;
   if(improved)A=max(A,lo(m,B,c)-d);
   assert(A>0);
   I U=hi(P+(d+1)/2-v,B,A);
   if(improved && 2*r>=B)U=min(U,hi(P-v,B,lo(m,B,c)-d));
   if(U<r)return 3;
   I Wmin=v+lo(A,r);
   // Complete triangle, both senses. For exchange use outward 1-V.
   I a=0,aa=0,ar=0,aar=0;
   if(b>w || v>c){
     bool f=b>w;
     I y=f?b:v,z=f?w:c;
     if(U<=y)return 4;
     I k=B+ratio(y-z,U-y);
     I t=lo(k,ratio(B-z,B-y));
     I s=lo(k,ratio(y,z));
     if(f){a=t;aa=s;}else{ar=t;aar=s;}
   }
   I rev=current(w,b,ar);
   I C=max(current(c,v,a),rev);
   I J=max(current(B-v,B-c,aa),current(B-b,B-w,aar));
   if(2*C<Wmin)return 5;
   I k=max(C,J);
   if(2*k<p)return 6;
   // Lower bound on raw order needed by conversions + A exchange
   I used=lo(p,B,k);
   if(J>C && Wmin)used+=lo(J-C,lo(Wmin,B,C),J);
   if(used>2*B)return 7;
   if(projected(x,p,P,m,M,U,rev,J))return 8;
   I next=hi(tau,2*B-used);
   if(next>=d)break;
   d=next;
 }
 return 0;
}
void walk(Box x,int dep=0){
 nodes++;depth=max(depth,dep);
 int v=decide(x);
 if(v){totals[v]++;return;}
 I a=x.h-x.l,b=x.c-x.b,c=x.w-x.v;
 if(min({a,b,c})<=2 || dep>100){
  cerr<<"UNRESOLVED "<<x.l<<' '<<x.h<<' '<<x.b<<' '<<x.c<<' '<<x.v<<' '<<x.w<<" nodes "<<nodes<<endl;exit(2);}
 // Split with overlapping endpoints. Changing priorities does not alter tests.
 Box y=x;
 if(a*6>=max(2*b,c))y.l=x.h=x.l+a/2;
 else if(2*b>=c)y.b=x.c=x.b+b/2;
 else y.v=x.w=x.v+c/2;
 walk(x,dep+1);walk(y,dep+1);
}
int main(){
 walk({B/200,14*B/100,0,B,0,B});
 long long leaves=0;for(int i=1;i<=8;i++){cout<<"reason "<<i<<": "<<totals[i]<<'\n';leaves+=totals[i];}
 assert(2*leaves==nodes+1 && totals[8]>0);
 cout<<"scale "<<B<<" cap "<<E<<" nodes "<<nodes<<" terminals "<<leaves<<" depth "<<depth<<'\n';
}
