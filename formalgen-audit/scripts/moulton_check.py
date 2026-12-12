"""Check the plant phototropism Lean model against Moulton, Oliveri & Goriely, PNAS 117:32226 (2020).

Usage: python3 -I moulton_check.py   (needs sympy)
"""
import sympy as sp
x,b,R,rho,phi,s,t,L,U,Q,eta,beta,th = sp.symbols('x b R rho phi s t L U Q eta beta theta', real=True)
# Lean: localGrowth b x = -x*b ; curvature = -(∫ x*g dA)/I ; stretch = 1 + (∫ g dA)/A
g = lambda xx: -xx*b
dA = lambda f: sp.integrate(sp.integrate(f(rho*sp.cos(phi))*rho,(phi,0,2*sp.pi)),(rho,0,R))
I2 = dA(lambda xx: xx**2); A = dA(lambda xx: 1)
print('I2 =',sp.simplify(I2),' (pi R^4/4)  A =',A)
u2_paper = sp.simplify(-dA(lambda xx: xx*g(xx))/I2)     # paper SI Eq.(1): I2 u2 = -∫ x1 g
gamma_paper = sp.simplify(dA(g)/A)                      # paper: A*gamma = ∫ g
print('paper u2 from Lean growth field =',u2_paper,'| Lean curvature_affine says = b  ->',sp.simplify(u2_paper-b)==0)
print('paper axial growth gamma =',gamma_paper,'| Lean stretch = 1 + gamma = 1  ->',gamma_paper==0)
# Time law: Lean db/dt = beta*q, q = eta*exp(-Q*(L-s)/U)*e(t-(L-s)/U); paper du2/dt = C*exp(-Q(l-s)/U)*e1(t-(l-s)/U)
e = sp.Function('e')
q = eta*sp.exp(-Q*(L-s)/U)*e(t-(L-s)/U)
paper = sp.Symbol('C')*sp.exp(-Q*(L-s)/U)*e(t-(L-s)/U)
print('Lean rate / paper rate =',sp.simplify(beta*q/paper),' -> identical law with C_photo = beta*eta')
# Frame: Lean rod tangent d3=(sin th, cos th) in (x,z), th' = k ; Lean transverse light uses d1=(cos th,-sin th)
d3 = sp.Matrix([sp.sin(th),0,sp.cos(th)]); d1 = sp.Matrix([sp.cos(th),0,-sp.sin(th)]); d2 = d3.cross(d1)
print('d2 = d3 x d1 =',list(d2),' right-handed:',sp.simplify(d1.cross(d2)-d3)==sp.zeros(3,1))
k=sp.Symbol('k'); d3p = sp.diff(d3,th)*k                # d3' with th' = k
u = sp.Matrix([0,k,0]) ; u_vec = u[0]*d1+u[1]*d2+u[2]*d3  # Cosserat: d3' = u x d3, u = u2 d2
print("Cosserat d3' = (u2 d2) x d3 matches Lean th'=k:", sp.simplify(u_vec.cross(d3)-d3p)==sp.zeros(3,1))
px,pz,X,Z = sp.symbols('p_x p_z X Z',real=True)
e1 = (sp.Matrix([px-X,0,pz-Z]).dot(d1))/sp.sqrt((px-X)**2+(pz-Z)**2)
lean_e = ((px-X)*sp.cos(th)-(pz-Z)*sp.sin(th))/sp.sqrt((px-X)**2+(pz-Z)**2)
print('Lean transverseLight == paper e1 = (unit tip->light) . d1 :', sp.simplify(e1-lean_e)==0)
# Direction sanity: light on the d1 side (e1>0) increases curvature, tangent turns toward d1 = toward light
print("d3' . d1 = ", sp.simplify(d3p.dot(d1)), "(positive when k>0: plant turns toward the light)")
