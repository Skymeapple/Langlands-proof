# Generates the linear_combination certificates for FormalPhys/DiracNodes2.lean (n_r = 2).
# Same method as dirac_node_certificates.py; Lean re-checks every certificate.
import sympy as sp
g,S,E,L,c,k,a,m=sp.symbols('g S E L c k a m')
N=2+g
rE=E*S-m*N; rL=L*S-m*a; rc=c*(N+S)-a; rg=g**2-(k**2-a**2); rS=S**2-(N**2+a**2)
D=a*c+g+k+2
Den=(2*E**2*a*g + 2*E**2*a*k + E**2*a + 2*E*L*a**2 - 2*E*L*g**2 - 2*E*L*g*k - 2*E*L*g - 2*E*L*k + 2*E*a*g*m + 2*E*a*k*m - 2*L**2*a*g - L**2*a - 2*L*g**2*m - 2*L*g*k*m - 2*L*g*m - 2*L*k*m - a*m**2)
A0=-a*D*(a**2 + g**2 + 2*g - k**2 + 1)
A1=-D*(-E*a**2 + E*g**2 + E*g - E*k**2 + E*k + 2*L*a*g + L*a + a**2*m + g**2*m + g*m - k**2*m + k*m)
B0=-(g+k)*D*(a**2 + g**2 + 2*g - k**2 + 1)
B1=D*(2*E*a*g + 2*E*a*k + E*a + L*a**2 - L*g**2 - 2*L*g*k - L*g - L*k**2 - L*k - a*m)
A2=Den; B2=-c*Den
A=[A0,A1,A2,0]; B=[B0,B1,B2,0]
def g1(j): return (g+j+k)*A[j]-(L*A[j-1] if j>0 else 0)-((E+m)*B[j-1] if j>0 else 0)-a*B[j]
def g2(j): return (g+j-k)*B[j]-(L*B[j-1] if j>0 else 0)+((E-m)*A[j-1] if j>0 else 0)+a*A[j]
eqs={f'g1_{j}':g1(j) for j in range(4)}; eqs.update({f'g2_{j}':g2(j) for j in range(4)})
def lean(e): return str(e).replace('**','^')
for n,P0 in eqs.items():
  P=sp.expand(P0); M=sp.Integer(1); qs={}
  if P==0: print(n,'RING'); continue
  for var,r,name in [(E,rE,'hE'),(L,rL,'hL'),(c,rc,'hc')]:
    d=sp.degree(P,var)
    if d<=0: qs[name]=0; continue
    lc=sp.LC(sp.Poly(r,var))
    q,rem=sp.pdiv(sp.Poly(P,var),sp.Poly(r,var))
    mult=lc**d
    for kk in qs: qs[kk]=sp.expand(qs[kk]*mult)
    qs[name]=q.as_expr(); P=sp.expand(rem.as_expr()); M=sp.expand(M*mult)
  if P!=0:
    q,R=sp.reduced(P,[rS,rg],S,g,k,a,m,c,E,L,order='lex')
  else: q,R=[0,0],0
  q=list(q)+[0]*(2-len(q))
  assert R==0,(n,R)
  qs['hS']=q[0]; qs['hg']=q[1]
  tot=sum(qs[kk]*{'hE':rE,'hL':rL,'hc':rc,'hS':rS,'hg':rg}[kk] for kk in qs)
  assert sp.expand(M*P0-tot)==0
  print(n,'MULT',sp.factor(M))
  print('  LC', ' + '.join(f'({lean(sp.factor(qs[kk]))}) * {kk}' for kk in qs if qs[kk]!=0) or '0')
