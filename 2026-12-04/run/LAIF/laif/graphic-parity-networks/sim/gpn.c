/* argv[1] mode bits: 1 = only singleton/binary terms (C1), 2 = wire t always holds x_t (C3),
   4 = some wire is never a control (C2), 8 = search with some wire never a target (always exists, 2509.10070 Thm 1.1), as asked in 2509.10070 Sec. 4.
   Perfect graphic parity network search (see gpn.py). stdin: n m u1 v1 ... ; stdout: "1 c t c t ..." or "0".
   Dead-state memo: open addressing on (rows packed, covered mask, budget). n <= 8, m <= 28. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#define HB 25
static uint64_t *HK; static uint32_t *HC; static uint8_t *HU; static long hfill;
static int n, m, eidx[256], path[64][2], plen; static uint32_t full; static int mode, noctl, notgt=-1;
static uint64_t pack(uint8_t *r){uint64_t k=0; for(int i=0;i<n;i++) k|=(uint64_t)r[i]<<(8*i); return k;}
static int lookup(uint64_t k, uint32_t c, int ins){
  uint64_t h=(k*0x9E3779B97F4A7C15ULL)^((uint64_t)c*0xC2B2AE3D27D4EB4FULL); h^=h>>29; size_t i=h&((1UL<<HB)-1);
  while(HU[i]){ if(HK[i]==k&&HC[i]==c) return 1; i=(i+1)&((1UL<<HB)-1);}
  if(ins && hfill < (1L<<HB)*3/4){HU[i]=1;HK[i]=k;HC[i]=c;hfill++;} return 0;}
/* nb: gates with non-binary output left; ni: gates with non-binary input left. Both are exactly n - 1 in a perfect
   network (Lemma 2.2 of 2509.10070 for the network and for its inverse, Prop. 2.1). */
static int dfs(uint8_t *r, uint32_t cov, int nb, int ni, int pc, int pt){
  int wrong=0, big=0, done=1; for(int i=0;i<n;i++){ if(r[i]!=(1u<<i)) wrong++; if(__builtin_popcount(r[i])>2) big++; }
  if(big>ni) return 0;
  if(cov==full && wrong==0) return 1;
  if(wrong>nb) return 0;
  uint64_t k=pack(r); uint32_t ck=cov|((uint32_t)nb<<26)|((uint32_t)ni<<29);
  if(lookup(k,ck,0)) return 0;
  for(int c=0;c<n;c++) for(int t=0;t<n;t++){ if(c==t||(noctl>>c&1)||t==notgt) continue;
    uint8_t nw=r[t]^r[c];
    if(pt>=0 && t!=pt && t!=pc && c!=pt && (c*8+t) < (pc*8+pt)) continue;  /* commuting adjacent gates in sorted order only */
    if((mode&1)&&__builtin_popcount(nw)>2) continue;
    if((mode&2)&&!(nw>>t&1)) continue; uint32_t cov2=cov; int nb2=nb, ni2=ni;
    if(__builtin_popcount(r[t])!=2){ if(!ni) continue; ni2--; }
    if(__builtin_popcount(nw)==2){ int e=eidx[nw]; if(e<0||(cov>>e&1)) continue; cov2|=1u<<e; }
    else { if(!nb) continue; nb2--; }
    uint8_t s=r[t]; r[t]=nw; path[plen][0]=c; path[plen][1]=t; plen++;
    if(dfs(r,cov2,nb2,ni2,c,t)) return 1;
    plen--; r[t]=s; }
  (void)done; lookup(k,ck,1); return 0;}
int main(int argc,char**argv){ mode=argc>1?atoi(argv[1]):0;
  HK=malloc(8UL<<HB); HC=malloc(4UL<<HB); HU=malloc(1UL<<HB);
  while(scanf("%d %d",&n,&m)==2){
    memset(eidx,-1,sizeof eidx); for(int e=0;e<m;e++){int u,v; scanf("%d %d",&u,&v); eidx[(1<<u)|(1<<v)]=e;}
    if(m>26){fprintf(stderr,"m > 26 unsupported\n"); return 1;}
    full=(m==32)?0xffffffffu:((1u<<m)-1); memset(HU,0,1UL<<HB); hfill=0; plen=0;
    uint8_t r[8]; for(int i=0;i<n;i++) r[i]=1u<<i;
    int ok=0, w=-1;
    if(mode&4){ for(w=0;w<n&&!ok;w++){ noctl=1<<w; memset(HU,0,1UL<<HB); hfill=0; plen=0; for(int i=0;i<n;i++) r[i]=1u<<i; ok=dfs(r,0,n-1,n-1,-1,-1);} }
    else if(mode&8){ noctl=0; for(w=0;w<n&&!ok;w++){ notgt=w; memset(HU,0,1UL<<HB); hfill=0; plen=0; for(int i=0;i<n;i++) r[i]=1u<<i; ok=dfs(r,0,n-1,n-1,-1,-1);} notgt=-1; }
    else { noctl=0; ok=dfs(r,0,n-1,n-1,-1,-1); }
    if(ok){ printf("1"); for(int i=0;i<plen;i++) printf(" %d %d",path[i][0],path[i][1]); printf("\n"); }
    else printf("0 %ld\n",hfill);
    fflush(stdout);}
  return 0;}
