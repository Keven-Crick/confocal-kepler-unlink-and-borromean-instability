// Linear-flow engine for ladder_instability.py. Copyright (c) 2026 Keven Crick. SPDX-License-Identifier: Apache-2.0
// Fixed point: signed 256-bit integers, 192 fraction bits. Reads exact integers, prints exact integers.
// Matrix part: midpoints only, one floor per dot product; the caller bounds the rounding.
// Jet part: midpoint plus double radius, inflated by (1+2^-40) and 2^-190 per operation.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <cmath>
#include <vector>
#include <string>
#include <iostream>
#include <functional>
typedef uint64_t u64; typedef unsigned __int128 u128; using std::vector;
static void die(const char*m){ printf("ERROR %s\n",m); exit(3); }
struct F{ u64 w[4]; };
static inline bool neg(const F&a){ return a.w[3]>>63; }
static inline F zero(){ F r; memset(&r,0,sizeof r); return r; }
static inline F add(const F&a,const F&b){ F r; u64 c=0; for(int i=0;i<4;i++){ u128 t=(u128)a.w[i]+b.w[i]+c; r.w[i]=(u64)t; c=(u64)(t>>64);} 
  if(neg(a)==neg(b)&&neg(r)!=neg(a)) die("overflow add");
  return r; }
static inline F minusF(const F&a){ if(a.w[3]==((u64)1<<63)&&!(a.w[0]|a.w[1]|a.w[2])) die("overflow neg");
  F r; u64 c=1; for(int i=0;i<4;i++){ u128 t=(u128)(~a.w[i])+c; r.w[i]=(u64)t; c=(u64)(t>>64);} return r; }
static inline F sub(const F&a,const F&b){ return add(a,minusF(b)); }
struct Acc{ u64 w[9]; void clr(){ memset(w,0,sizeof w);} 
  inline void mac(const F&a,const F&b){ u64 p[9]; memset(p,0,sizeof p);
    for(int i=0;i<4;i++){ u64 c=0; for(int j=0;j<4;j++){ u128 t=(u128)a.w[i]*b.w[j]+p[i+j]+c; p[i+j]=(u64)t; c=(u64)(t>>64);} p[i+4]=c; }
    if(neg(a)){ u64 br=0; for(int i=0;i<4;i++){ u128 t=(u128)p[i+4]-b.w[i]-br; p[i+4]=(u64)t; br=(t>>64)?1:0; } }
    if(neg(b)){ u64 br=0; for(int i=0;i<4;i++){ u128 t=(u128)p[i+4]-a.w[i]-br; p[i+4]=(u64)t; br=(t>>64)?1:0; } }
    p[8]=(p[7]>>63)?~(u64)0:0; u64 c=0; for(int i=0;i<9;i++){ u128 t=(u128)w[i]+p[i]+c; w[i]=(u64)t; c=(u64)(t>>64);} }
  inline F shr()const{ F r; for(int i=0;i<4;i++) r.w[i]=w[3+i]; u64 s=(r.w[3]>>63)?~(u64)0:0; if(w[7]!=s||w[8]!=s) die("overflow mul"); return r; } };
static inline F mul(const F&a,const F&b){ Acc A; A.clr(); A.mac(a,b); return A.shr(); }
static F divs(F a,u64 k){ bool n=neg(a); if(n) a=minusF(a); u128 rem=0; F r; for(int i=3;i>=0;i--){ u128 t=(rem<<64)|a.w[i]; r.w[i]=(u64)(t/k); rem=t%k; } return n?minusF(r):r; } // toward zero, error < 1 ulp
static F muls(F a,u64 k){ bool n=neg(a); if(n) a=minusF(a); u64 c=0; F r; for(int i=0;i<4;i++){ u128 t=(u128)a.w[i]*k+c; r.w[i]=(u64)t; c=(u64)(t>>64);} if(c||(r.w[3]>>63)) die("overflow muls"); return n?minusF(r):r; }
static double dbl(F a){ bool n=neg(a); if(n) a=minusF(a); double x=0; for(int i=3;i>=0;i--) x=x*18446744073709551616.0+(double)a.w[i]; x=ldexp(x,-192); return n?-x:x; }
static const double UP=1.0+ldexp(1,-40), TI=ldexp(1,-190);
static double ub(const F&a){ return fabs(dbl(a))*UP+TI; }
static F rd(){ std::string s; if(!(std::cin>>s)) die("input"); bool n=s[0]=='-'; if(n) s=s.substr(1); if(s.size()>64) die("input size"); F r=zero(); s=std::string(64-s.size(),'0')+s;
  for(int i=0;i<4;i++) r.w[3-i]=strtoull(s.substr(16*i,16).c_str(),0,16); if(r.w[3]>>63) die("input range"); return n?minusF(r):r; }
static std::string hx(F a){ bool n=neg(a); if(n) a=minusF(a); char b[80]; snprintf(b,80,"%s%016llx%016llx%016llx%016llx",n?"-":"",(unsigned long long)a.w[3],(unsigned long long)a.w[2],(unsigned long long)a.w[1],(unsigned long long)a.w[0]); return b; }
struct B{ F m; double r; };
static inline B badd(const B&a,const B&b){ return {add(a.m,b.m),(a.r+b.r)*UP}; }
static inline B bneg(const B&a){ return {minusF(a.m),a.r}; }
static inline B bmul(const B&a,const B&b){ return {mul(a.m,b.m),(ub(a.m)*b.r+ub(b.m)*a.r+a.r*b.r)*UP+TI}; }
static inline B bmuls(const B&a,u64 k){ return {muls(a.m,k),a.r*(double)k*UP}; }
static inline B bdivs(const B&a,u64 k){ return {divs(a.m,k),a.r/(double)k*UP+TI}; }
typedef vector<B> J;
static const B B0={zero(),0.0};
static J conv(const J&a,const J&b,int P){ J r(P+1,B0); for(int n=0;n<=P;n++) for(int k=0;k<=n;k++) r[n]=badd(r[n],bmul(a[k],b[n-k])); return r; }
static J powj(const J&s,const B&inv,const B&u0,int c,int P){ // u=s^a, a=-3/2 (c=1) or -5/2 (c=3)
  J u(P+1,B0); u[0]=u0; for(int n=1;n<=P;n++){ B t=B0; for(int k=1;k<=n;k++) t=badd(t,bmuls(bmul(s[k],u[n-k]),2*n+c*k)); u[n]=bneg(bdivs(bmul(inv,t),2*n)); } return u; }
int main(){
  int N,P,S,K; double jr; if(!(std::cin>>N>>P>>S>>K>>jr)) die("header"); int d=3*N,D=2*d;
  vector<int> perm(N); for(auto&x:perm) std::cin>>x; vector<double> dum;
  B H2; H2.m=rd(); H2.r=jr;
  F one=zero(); one.w[3]=1;
  vector<F> Y(d*D,zero()),U(d*D,zero()); // stored [col*d+row]
  for(int i=0;i<d;i++){ Y[i*d+i]=one; U[(d+i)*d+i]=one; }
  // block row and column sums: for each scaling the caller needs max_i(sum|yy|), etc.
  auto sums=[&](const std::function<double(int,int)>&g){ double r[4]={0,0,0,0},c[4]={0,0,0,0}; for(int b=0;b<4;b++){ int R0=(b/2)*d,C0=(b%2)*d; for(int i=0;i<d;i++){ double s=0,t=0; for(int j=0;j<d;j++){ s=(s+g(R0+i,C0+j))*UP; t=(t+g(R0+j,C0+i))*UP; } if(s>r[b]) r[b]=s; if(t>c[b]) c[b]=t; } }
    printf(" %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g",r[0],r[1],r[2],r[3],c[0],c[1],c[2],c[3]); };
  auto state=[&](int i,int j){ return i<d?ub(Y[(size_t)j*d+i]):ub(U[(size_t)j*d+i-d]); };
  vector<vector<F>> C(P+1,vector<F>(d*D)),A(P+1,vector<F>(d*d));
  for(int st=0;st<S;st++){
    printf("STEP %d",st); sums(state);
    vector<vector<J>> q(N,vector<J>(3,J(P+1)));
    for(int i=0;i<N;i++) for(int c=0;c<3;c++) for(int n=0;n<=P;n++){ q[i][c][n].m=rd(); q[i][c][n].r=jr; }
    vector<B> AB((size_t)(P+1)*d*d,B0); auto at=[&](int n,int i,int j)->B&{ return AB[((size_t)n*d+i)*d+j]; };
    for(int i=0;i<N;i++) for(int j=i+1;j<N;j++){
      B u0,v0,inv; inv.m=rd(); u0.m=rd(); v0.m=rd(); inv.r=u0.r=v0.r=jr;
      J Dc[3]; for(int c=0;c<3;c++){ Dc[c]=J(P+1); for(int n=0;n<=P;n++) Dc[c][n]=badd(q[j][c][n],bneg(q[i][c][n])); }
      J DD[3][3]; for(int a=0;a<3;a++) for(int b=a;b<3;b++) DD[a][b]=conv(Dc[a],Dc[b],P);
      J s(P+1); for(int n=0;n<=P;n++) s[n]=badd(badd(DD[0][0][n],DD[1][1][n]),DD[2][2][n]);
      J u=powj(s,inv,u0,1,P),v=powj(s,inv,v0,3,P);
      for(int a=0;a<3;a++) for(int b=a;b<3;b++){ J w=conv(v,DD[a][b],P); for(int n=0;n<=P;n++){ B g=bneg(bmuls(w[n],3)); if(a==b) g=badd(g,u[n]); g=bmul(g,H2); B mg=bneg(g);
          for(int f=0;f<(a==b?1:2);f++){ int x=f?b:a,y=f?a:b; at(n,3*i+x,3*j+y)=g; at(n,3*j+x,3*i+y)=g; at(n,3*i+x,3*i+y)=badd(at(n,3*i+x,3*i+y),mg); at(n,3*j+x,3*j+y)=badd(at(n,3*j+x,3*j+y),mg);} } }
    }
    double ea=0; for(auto&x:AB) if(x.r>ea) ea=x.r; for(int n=0;n<=P;n++) for(int i=0;i<d*d;i++) A[n][i]=AB[(size_t)n*d*d+i].m;
    C[0]=Y; C[1]=U; double cm=0;
    for(int n=0;n+2<=P;n++) for(int c=0;c<D;c++) for(int i=0;i<d;i++){ Acc a; a.clr(); for(int j=0;j<=n;j++){ const F*x=&A[j][i*d],*y=&C[n-j][c*d]; for(int m=0;m<d;m++) a.mac(x[m],y[m]); } C[n+2][c*d+i]=divs(a.shr(),(u64)(n+1)*(n+2)); }
    for(int n=0;n<=P;n++) for(auto&x:C[n]){ double z=ub(x); if(z>cm) cm=z; }
    for(int e=0;e<d*D;e++){ F y=zero(),v=zero(); for(int n=P;n>=0;n--){ y=add(y,C[n][e]); if(n) v=add(v,muls(C[n][e],n)); } Y[e]=y; U[e]=v; }
    printf(" %.17g %.17g\n",ea,cm); fflush(stdout);
  }
  // relabel: body i at the end of the arc sits where body perm[i] started
  vector<F> M(D*D),Pw,Q(D*D); for(int c=0;c<D;c++) for(int i=0;i<N;i++) for(int a=0;a<3;a++){ M[c*D+3*perm[i]+a]=Y[c*d+3*i+a]; M[c*D+d+3*perm[i]+a]=U[c*d+3*i+a]; }
  vector<F> Mt(D*D); for(int i=0;i<D;i++) for(int j=0;j<D;j++) Mt[i*D+j]=M[j*D+i];
  Pw=M; for(int p=1;p<=K;p++){
    F tr=zero(); for(int i=0;i<D;i++) tr=add(tr,Pw[i*D+i]); printf("POW %d %s",p,hx(tr).c_str()); sums([&](int i,int j){ return ub(Pw[(size_t)j*D+i]); }); printf("\n"); fflush(stdout);
    if(p<K){ for(int c=0;c<D;c++) for(int i=0;i<D;i++){ Acc a; a.clr(); for(int m=0;m<D;m++) a.mac(Mt[i*D+m],Pw[c*D+m]); Q[c*D+i]=a.shr(); } Pw.swap(Q); }
  }
  printf("DONE\n"); }
