# Computer-algebra cross-check (SymPy), NOT a Lean proof: builds the Kerr 2-jet in
# (t, r, x = cos θ, φ) coordinates, verifies all 16 Ricci components cancel, and
# writes the Christoffel / derivative tables a Lean proof would need (kerr_tables.lean).
import sympy as sp, itertools, sys
r,x,a,M=sp.symbols('r x a M')
Sig=r**2+a**2*x**2; Del=r**2-2*M*r+a**2; s2=1-x**2
SIG,DEL,S2="(r^2 + a^2*x^2)","(r^2 - 2*M*r + a^2)","(1 - x^2)"
g=sp.zeros(4)
g[0,0]=-(1-2*M*r/Sig); g[0,3]=g[3,0]=-2*M*a*r*s2/Sig
g[1,1]=Sig/Del; g[2,2]=Sig/s2; g[3,3]=(r**2+a**2+2*M*a**2*r*s2/Sig)*s2
X=[None,r,x,None]
gi=g.inv().applyfunc(sp.cancel)
def d(e,k): return sp.Integer(0) if X[k] is None else sp.diff(e,X[k])
N=range(4)
dg=[[[sp.cancel(d(g[i,j],k)) for j in N] for i in N] for k in N]
ddg=[[[[sp.cancel(d(dg[k][i][j],l)) for j in N] for i in N] for k in N] for l in N]
dgi=[[[sp.cancel(-sum(gi[A,p]*dg[l][p][q]*gi[q,D] for p in N for q in N)) for D in N] for A in N] for l in N]
G=[[[sp.cancel(sp.Rational(1,2)*sum(gi[A,D]*(dg[B][D][C]+dg[C][D][B]-dg[D][B][C]) for D in N)) for C in N] for B in N] for A in N]
dG=[[[[sp.cancel(sp.Rational(1,2)*sum(dgi[k][A][D]*(dg[B][D][C]+dg[C][D][B]-dg[D][B][C]) + gi[A,D]*(ddg[k][B][D][C]+ddg[k][C][D][B]-ddg[k][D][B][C]) for D in N)) for C in N] for B in N] for A in N] for k in N]
# sanity: Ricci flat
for b in N:
  for dd in N:
    R=sum(dG[cc][A][dd][b]-dG[dd][A][cc][b] if cc==A else 0 for A in N for cc in N) if False else sum(dG[A][A][dd][b]-dG[dd][A][A][b]+sum(G[A][A][e]*G[e][dd][b]-G[A][dd][e]*G[e][A][b] for e in N) for A in N)
    assert sp.cancel(R)==0,(b,dd)
print("ricci flat ok",file=sys.stderr)
def lean(e):
    e=sp.cancel(e)
    if e==0: return "0"
    n,dn=sp.fraction(e)
    i=j=k=0
    while sp.rem(sp.Poly(dn,r,x,a,M),sp.Poly(Sig,r,x,a,M)).is_zero and sp.degree(dn,r)>0 and sp.cancel(dn/Sig).is_polynomial(r,x,a,M):
        dn=sp.cancel(dn/Sig); i+=1
    while sp.cancel(dn/Del).is_polynomial(r,x,a,M) and sp.degree(dn,r)>0:
        dn=sp.cancel(dn/Del); j+=1
    while sp.cancel(dn/s2).is_polynomial(r,x,a,M) and sp.degree(dn,x)>0:
        dn=sp.cancel(dn/s2); k+=1
    assert dn.is_number, (e,dn)
    n=sp.expand(n/dn)
    den=[]
    if i: den.append(SIG+("" if i==1 else f"^{i}"))
    if j: den.append(DEL+("" if j==1 else f"^{j}"))
    if k: den.append(S2+("" if k==1 else f"^{k}"))
    ns=sp.sstr(n).replace('**','^')
    if not den: return f"({ns})"
    return f"({ns}) / ({' * '.join(den)})"
def table(name,arr,idx):
    def rec(v,depth):
        if depth==idx:
            return lean(v)
        return "![" + ", ".join(rec(v[i],depth+1) for i in N) + "]"
    cnt=0
    for ix in itertools.product(N,repeat=idx):
        v=arr
        for i in ix: v=v[i]
        if sp.cancel(v)!=0: cnt+=1
    return f"def {name} (M a r x : ℝ) : "+"Fin 4 → "*idx+"ℝ :=\n  "+rec(arr,0)+"\n", cnt
out=[]
for nm,arr,idx in [("gK",[[g[i,j] for j in N] for i in N],2),("giK",[[gi[i,j] for j in N] for i in N],2),("dgK",dg,3),("ddgK",ddg,4),("dgiK",dgi,3),("ΓK",G,3),("dΓK",dG,4)]:
    t,nl=table(nm,arr,idx); out.append(t); print(nm,nl,file=sys.stderr)
open('kerr_tables.lean','w').write("\n".join(out))
