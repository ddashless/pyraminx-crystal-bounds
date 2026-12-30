// dumpgen F F2 : the generator words of a stage, one per line
#include "stage.h"
int main(int c,char**v){Stage s(strtoul(v[1],0,16),strtoul(v[2],0,16));for(int m:s.mvs){for(u8 z:WORD[m])printf("%d ",z);puts("");}}
