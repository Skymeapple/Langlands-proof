# Generates the linear_combination certificates used in FormalPhys/DiracNodes.lean
# (pseudo-division by the linear relations for E, L, c, then reduction modulo
# gamma^2 = k^2 - a^2 and S^2 = (1+gamma)^2 + a^2). Lean re-checks every certificate.
import sympy as sp
g,S,E,L,c,k,a,m=sp.symbols('g S E L c k a m')
N=1+g
rE=E*S-m*N; rL=L*S-m*a; rc=c*(N+S)-a; rg=g**2-(k**2-a**2); rS=S**2-(N**2+a**2)
D=N+k+a*c
A0=a*D; B0=(g+k)*D; A1=L*a+(E+m)*(g+k); B1=-c*A1
eqs={'e1m1':(g+k)*A0-a*B0, 'e10':A1+(g+k)*A1-L*A0-(E+m)*B0-a*B1, 'e11':-L*A1-(E+m)*B1,
     'e2m1':(g-k)*B0+a*A0, 'e20':B1+(g-k)*B1-L*B0+(E-m)*A0+a*A1, 'e21':-L*B1+(E-m)*A1}
def lean(e): return str(e).replace('**','^')
for n,P in eqs.items():
  P=sp.expand(P); M=sp.Integer(1); qs={}
  for var,r,name in [(E,rE,'hE'),(L,rL,'hL'),(c,rc,'hc')]:
    d=sp.degree(P,var)
    if d<=0: qs[name]=0; continue
    lc=sp.LC(sp.Poly(r,var))
    q,rem=sp.pdiv(sp.Poly(P,var),sp.Poly(r,var))
    mult=lc**d
    # previous quotients scale
    for kk in qs: qs[kk]=sp.expand(qs[kk]*mult)
    qs[name]=q.as_expr(); P=sp.expand(rem.as_expr()); M=sp.expand(M*mult)
  q,R=sp.reduced(P,[rS,rg],S,g,k,a,m,c,E,L,order='lex') if P!=0 else ([0,0],0)
  q=list(q)+[0]*(2-len(q))
  assert R==0,(n,R)
  qs['hS']=q[0]; qs['hg']=q[1]
  # verify
  tot=sum(qs[kk]*{'hE':rE,'hL':rL,'hc':rc,'hS':rS,'hg':rg}[kk] for kk in qs)
  assert sp.expand(M*eqs[n]-tot)==0
  print(n,'MULT',sp.factor(M))
  print('  LC', ' + '.join(f'({lean(sp.factor(qs[kk]))}) * {kk}' for kk in qs if qs[kk]!=0) or '0')
