# Replays scrambles and solutions with moves built from a real solid in space (ck1.py), not from the search program.
# Scramble/solution files hold the program's move numbers; ck1.py has already matched face and turn sense.
import sys;sys.path.insert(0,".")
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()) as z:
    src=open('ck1.py').read().replace("if p==mv[4*F]: sgn.add(s);break","if p==mv[4*F]: sgn.add(s);GEN[F]=p;break")
    GEN={};exec(src)
gen=[]
for F in range(12):
    p=GEN[F];q=p
    for e in range(4): gen.append(q);q=[p[i] for i in q]
with open('ck/moves.txt','w') as f:
    for p in gen: f.write(' '.join(map(str,p))+'\n')
print(len(gen),'moves written from the solid')
