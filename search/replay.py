# Replays scrambles and solutions with moves built from a real solid in space (ck1.py), not from the search program.
# Scramble/solution files hold the program's move numbers; ck1.py has already matched face and turn sense.
import sys,io,contextlib
with contextlib.redirect_stdout(io.StringIO()) as z:
    src=open('ck1.py').read().replace("if p==mv[4*F]: sgn.add(s);break","if p==mv[4*F]: sgn.add(s);GEN[F]=p;break")
    GEN={};exec(src)
gen=[]
for F in range(12):
    p=GEN[F];q=p
    for e in range(4): gen.append(q);q=[p[i] for i in q]
I=list(range(120));n=bad=0;L=[]
for l in open(sys.argv[1]):
    s,w,b=l.split('|');p=I
    for x in map(int,s.split()): p=[gen[x][i] for i in p]
    assert p!=I
    w=list(map(int,w.split()))
    for x in w: p=[gen[x][i] for i in p]
    n+=1;L.append(len(w));bad+=p!=I or len(w)>int(b)
print("replayed",n,"bad",bad,"longest",max(L),"mean",sum(L)/n)
