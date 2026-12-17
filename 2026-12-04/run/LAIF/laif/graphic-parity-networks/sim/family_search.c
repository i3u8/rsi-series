/* Perfect graphic parity network search for G_{a,b} = K_1 v K_{a,b} with a fixed set U of never-targeted wires.
   usage: family_search a b Umask [maxw] [commute] [HB] [noprune] [sym]
   Wires: A = 0..a-1, B = a..a+b-1, apex z = a+b. Every wire outside U must be a target, no wire of U is one.
   Exact DFS with a dead-state memo. Prunings (from the counting in the proof of the finiteness theorem):
   (P1) non-binary outputs left  nb >= wrong + untouched        (each such wire still needs its final singleton)
   (P2) non-binary inputs left   ni >= untouched + #wrong wires holding a non-binary term
   (P3) AB edges left <= z-edge occurrences still consumable + non-binary terms still consumable + AB-to-AB gates still possible,
        and the time-reversed bound (P3')
   noprune=1 switches P3 off (independent check of P3).
   commute=1 adds the sorted-order rule for commuting adjacent gates (used only to find networks, not for "none").
   stdout: "1 c t c t ..." or "0 <memo fill> <memo full?>". */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
static int HB=24; static u128 *HK; static uint64_t *HC; static uint8_t *HU; static long hfill, hcap; static int hover;
static int n, m, A, B, Z, U, maxw=99, commute=0, noprune=0, sym=1, eidx[1024], path[80][2], plen;
static uint32_t full, zmask; static int amask, bmask; static long nodes;
#define PC(x) __builtin_popcount(x)
static int lookup(u128 k, uint64_t c, int ins){
  uint64_t h=((uint64_t)k*0x9E3779B97F4A7C15ULL)^((uint64_t)(k>>64)*0xD6E8FEB86659FD93ULL)^(c*0xC2B2AE3D27D4EB4FULL); h^=h>>29;
  size_t i=h&(hcap-1);
  while(HU[i]){ if(HK[i]==k&&HC[i]==c) return 1; i=(i+1)&(hcap-1);}
  if(ins){ if(hfill < hcap*3/4){HU[i]=1;HK[i]=k;HC[i]=c;hfill++;} else hover=1; } return 0;}
static int dfs(uint16_t *r, uint32_t cov, int nb, int ni, int touched, int usedv, int pc, int pt){
  int wrong=0, nbin=0, w4z=0, mu=0, zon=0, abon=0;
  for(int i=0;i<n;i++){ int w=PC(r[i]); if(r[i]!=(1u<<i)){ wrong++; if(w!=2) nbin++; }
    if(w==4 && (r[i]>>Z&1)) w4z++;
    if(w==4 && PC(r[i]&amask)==2 && PC(r[i]&bmask)==2){
      int a1=__builtin_ctz(r[i]&amask), a2=31-__builtin_clz(r[i]&amask), b1=__builtin_ctz(r[i]&bmask), b2=31-__builtin_clz(r[i]&bmask);
      int e11=eidx[(1<<a1)|(1<<b1)], e22=eidx[(1<<a2)|(1<<b2)], e12=eidx[(1<<a1)|(1<<b2)], e21=eidx[(1<<a2)|(1<<b1)];
      /* a matching of the 4-cycle can serve an AB-to-AB gate only while not both of its edges are produced */
      mu += !((cov>>e11&1)&&(cov>>e22&1)) + !((cov>>e12&1)&&(cov>>e21&1)); }
    if(w==2){ if(r[i]>>Z&1) zon++; else abon++; } }
  int untouched = n - PC(U) - PC(touched);
  if(cov==full && wrong==0 && untouched==0) return 1;
  int fut = nb - wrong - untouched;      /* intermediate non-binary outputs still allowed */
  if(fut < 0) return 0;                                                /* P1 */
  if(ni < untouched+nbin) return 0;                                    /* P2 */
  int rab = PC(~cov & full & ~zmask), rz = PC(~cov & zmask);
  int zt = !(U>>Z&1), zun = zt && !(touched>>Z&1), zopen = zt && (zun || r[Z]!=(1u<<Z));
  if(!noprune){
  /* P3: AB edges still to produce <= consumable z-edges + consumable non-binary terms + AB-to-AB gates */
  /* penalties: the first z-edge output consumes a non-binary term (one credit lost) or needs a weight-4 control with z,
     which is present (w4z) or a future intermediate term credited with 2 AB-to-AB gates it cannot serve; the first
     gate on wire z and the last gate on wire z consume a term that does not become an AB edge */
  { int p1 = (w4z==0 && rz==A+B), pen = (p1>zun?p1:zun) + zopen;
    if(rab > rz + zon + (untouched+nbin+fut) + mu + 2*fut - pen) return 0; }
  /* P3': AB edges still to consume <= z-edges to produce + non-binary outputs left + AB-to-AB gates */
  { int p1 = (w4z==0 && fut==0 && rz+zon>0), pen = zun + (p1>zopen?p1:zopen);
    if(rab + abon > rz + nb + mu + 2*fut - pen) return 0; }
  }
  nodes++;
  u128 k=0; for(int i=0;i<n;i++) k|=(u128)r[i]<<(10*i);
  uint64_t ck=cov|((uint64_t)nb<<32)|((uint64_t)ni<<36)|((uint64_t)touched<<40)|((uint64_t)usedv<<50);
  if(lookup(k,ck,0)) return 0;
  /* symmetry: a vertex whose wire was never control or target is "fresh"; fresh vertices of one class (A or B,
     in U or not) are interchangeable, so only the lowest fresh one of each class may enter a gate */
  int blocked=0; { int seen=0; for(int i=0;i<A+B;i++) if(!(usedv>>i&1)){ int cl=(i>=A)*2+(U>>i&1); if(seen>>cl&1) blocked|=1<<i; else seen|=1<<cl; } }
  for(int c=0;c<n;c++) for(int t=0;t<n;t++){ if(c==t||(U>>t&1)) continue;
    if(sym && ((blocked>>c&1)||(blocked>>t&1))) continue;
    if(commute && pt>=0 && t!=pt && t!=pc && c!=pt && (c*16+t) < (pc*16+pt)) continue;
    uint16_t nw=r[t]^r[c]; int w=PC(nw);
    if(w>maxw) continue;
    uint32_t cov2=cov; int nb2=nb, ni2=ni;
    if(PC(r[t])!=2){ if(!ni) continue; ni2--; }
    if(w==2){ int e=eidx[nw]; if(e<0||(cov>>e&1)) continue; cov2|=1u<<e; }
    else { if(!nb) continue; nb2--; }
    uint16_t s=r[t]; r[t]=nw; path[plen][0]=c; path[plen][1]=t; plen++;
    if(dfs(r,cov2,nb2,ni2,touched|1<<t,usedv|1<<t|1<<c,c,t)) return 1;
    plen--; r[t]=s; }
  lookup(k,ck,1); return 0;}
int main(int argc,char**argv){
  if(argc<4){fprintf(stderr,"usage: a b Umask [maxw] [commute] [HB] [noprune] [sym]\n"); return 2;}
  A=atoi(argv[1]); B=atoi(argv[2]); U=atoi(argv[3]); if(argc>4) maxw=atoi(argv[4]); if(argc>5) commute=atoi(argv[5]); if(argc>6) HB=atoi(argv[6]); if(argc>7) noprune=atoi(argv[7]); if(argc>8) sym=atoi(argv[8]);
  n=A+B+1; Z=A+B; m=0; memset(eidx,-1,sizeof eidx); zmask=0;
  if(n>10||A*B+A+B>31||U==0){fprintf(stderr,"unsupported\n"); return 2;}
  for(int i=0;i<A;i++) for(int j=A;j<A+B;j++) eidx[(1<<i)|(1<<j)]=m++;
  for(int i=0;i<A+B;i++){ zmask|=1u<<m; eidx[(1<<i)|(1<<Z)]=m++; }
  full=(1u<<m)-1; amask=(1<<A)-1; bmask=((1<<(A+B))-1)&~amask; hcap=1L<<HB; HK=malloc(16UL<<HB); HC=malloc(8UL<<HB); HU=calloc(1UL<<HB,1);
  uint16_t r[10]; for(int i=0;i<n;i++) r[i]=1u<<i;
  int ok=dfs(r,0,n-1,n-1,0,0,-1,-1);
  if(ok){ printf("1"); for(int i=0;i<plen;i++) printf(" %d %d",path[i][0],path[i][1]); printf("\n"); }
  else printf("0 %ld %d nodes %ld\n",hfill,hover,nodes);
  return 0;}
