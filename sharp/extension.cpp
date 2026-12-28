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
const I H=5020000*(B/1000000),E=hi(H,H),tau=hi(H-B,B,H+B);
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
// For a strict projection certificate test the full slab 24.407<=exp(F)<=E.
bool projected(Box x,I p,I P,I m,I M,I U,I rev,I J,I d){
 auto [l,h,b,c,v,w]=x;
 if(l>=4*B/100 && b>=w+B/20 && 2*rev+16*B/100<=p && 2*J+16*B/100<=p && 2*(J+c-v)<=p
  && 2*current(c,v,0)<=p+lo(b-w,49*B/1000))return true;
 if(l<4*B/100||h>B/10||b<82*B/100||c>97*B/100||v<49*B/100||w>85*B/100
    ||lo(b,b)<M||2*rev+16*B/100>p||2*J+16*B/100>p||p-w<=M)return false;
 I dl=lo(b,p-w-M,M),du=hi(c,P-v-m,m); // L0-b
 if(dl<=B/1000)return false;
 I S=lo(B-w,B+lo(b-w,B,du),B-b);
 I T=hi(B-v,B+hi(c-v,B,dl),B-c);
 if(S<=B||T>=7*B||lo(b,lo(S,S))<=hi(E,w))return false;
 // cost in [24.407,E]. Test all non-conversion gains with turnover penalty included
 const I e=24407*(B/1000);
 I K=hi(c-lo(e,v,hi(T,T)),B,e-B);
 K=hi(K,hi(B-v,c-v,B-c),lo(dl,dl));
 I loss=hi(2*K,B,m);
 I gap=p/2-(c-v);
 I a=c+d;
 I lowK=lo(b-hi(E,w,lo(S,S)),B,E-B);
 lowK=lo(lowK,lo(B-w,b-w,B-b),hi(du,du));
 I alpha=lo(lo(2*lowK,B,M),b-d);
 if(hi(max(B-alpha,hi(loss,a)-B),J)>gap)return false;
 if(hi(loss,hi(a,U-v))>gap)return false;
 if(hi(loss,hi(P-v,B-v))>gap)return false;
 if(hi(loss,hi(M,U-v))>gap)return false;
 if(hi(loss,hi(P-v-m,tau))>gap)return false;
 if(b-w<B/20)return false;
 return true;
}
int decide(Box x){
 auto [l,h,b,c,v,w]=x;
 I p=12*B/10+l,P=12*B/10+h;
 if(p>2*tau)return 1;
 I d=2*tau-p;
 I m=g(clamp(B/10,l,h)),M=max(g(h),g(l))+1;
 I r=max(b,v);
 I prior=100*B;
 for(int rep=0;rep<15;rep++){
   I den=max(c+d,hi(c,B,B-d));
   if(!den || hi(2*tau,den)<m)return 2; // n < 2 tau
   I A=lo(m,B,den)-d;
   bool improved=lo(b,b)>=M;
   if(improved)A=max(A,lo(m,B,c)-d);
   assert(A>0);
   I U=hi(P+(d+1)/2-v,B,A);
   if(improved && 2*r>=B)U=min(U,hi(P-v,B,lo(m,B,c)-d));
   U=min(U,prior);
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
   if(projected(x,p,P,m,M,U,rev,J,d))return 8;
   I next=hi(tau,2*B-used);
   I alt=U;
   if(improved && b>w && 2*max(J,rev)<p){
     I cost=max({hi(U-v,B),hi(hi(M,tau,lo(b,b)),U),hi(J,p,p+2*J)});
     I extra=hi(cost,2*(2*C-p),p);
     alt=min(alt,hi(c,P-v+extra,m));
   }
   if(next>=d && alt>=U)break;
   prior=alt;
   next=min(d,next);
   d=next;
 }
 return 0;
}
void walk(Box x,int dep=0){
 if(++nodes>4000000){cerr<<"limit "<<x.l<<" "<<x.b<<" "<<x.v<<endl;exit(3);}depth=max(depth,dep);
 int v=decide(x);
 if(v){totals[v]++;return;}
 I a=x.h-x.l,b=x.c-x.b,c=x.w-x.v;
 if(min({a,b,c})<=2 || dep>72){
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
