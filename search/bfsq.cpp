#include "stage.h"
int main(int c,char**v){setvbuf(stdout,0,_IOLBF,0);for(int i=1;i+1<c;i+=2){auto t0=chrono::steady_clock::now();Table t(strtoul(v[i],0,16),strtoul(v[i+1],0,16));t.build();printf("HIST %s %s",v[i],v[i+1]);double a=0;for(u64 x:t.hist)printf(" %llu",(unsigned long long)x),a+=x;puts("");
 double s=0,q=0;for(int d=t.maxd;d>=0;d--){double s2=s+t.hist[d];if(s2>=a*1e-3){q=d+log(a*1e-3/max(s,.5))/log(s2/max(s,.5))*-1;break;}s=s2;}
 printf("RESULT %s %s digits %.2f max %d q %.2f time %.1f\n",v[i],v[i+1],log10(a),t.maxd,q,chrono::duration<double>(chrono::steady_clock::now()-t0).count());munmap(t.d,t.N);}}
