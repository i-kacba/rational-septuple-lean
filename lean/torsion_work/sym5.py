from sympy import *
s,k,h,y,Y,K2,u_,a,u,c,d,D2=symbols('s k h y Y K2 u_ a u c d D2')
def coeff(G, var, val):
    # G rational in var (var stands for y^2 or k^2 etc.); return c with G = c*(var - val)
    G=together(G)
    assert simplify(G.subs(var,val))==0, simplify(G.subs(var,val))
    return factor(cancel(G/(var-val)))
# ConjugateIdentity, with Y=y^2 and K2=k^2
cub=h**3-h**2-s**2*h+s**2
up=((y-s)/h)**2+1-h; vn=((-y-s)/h)**2+1-h
L=h-1
G1=expand(up+vn-2*s**2*(2-h)/h**2).subs(y**2,Y)
print('CI1 c_E =',coeff(G1,Y,cub))
G2=expand(up*vn-s**2*(s**2+4-4*h)/h**2)
G2=G2.subs(y**4,Y**2).subs(y**2,Y)
print('CI2 c_E =',coeff(G2,Y,cub))
ra=1-up-vn+up*vn/s**2; rb=1-up*vn/s**2
G3=expand(h**2*ra-(L**2+K2*(1-2*L))).subs(y**4,Y**2).subs(y**2,Y)
# two relations: Y=cub, K2=1-s^2 ; G3 = cE*(Y-cub) + cK*(K2-(1-s^2))
cK=coeff(G3.subs(Y,cub),K2,1-s**2); cE=coeff(G3.subs(K2,1-s**2),Y,cub)
print('CI3 c_E =',cE,' c_K =',cK, ' check', simplify(G3-cE*(Y-cub)-cK*(K2-1+s**2)))
G4=expand(h**2*rb-(L**2+6*L+K2)).subs(y**4,Y**2).subs(y**2,Y)
cK=coeff(G4.subs(Y,cub),K2,1-s**2); cE=coeff(G4.subs(K2,1-s**2),Y,cub)
print('CI4 c_E =',cE,' c_K =',cK, ' check', simplify(G4-cE*(Y-cub)-cK*(K2-1+s**2)))
# EllipticChange x-part: j=(4c+(3c^2+1)k)/(2d), X=1+ck ; goal j^2-(-1)-X-X = 1+L, L=(c^2-1)^2 k^2/D, D=4c(2c+(1+c^2)k)
X=1+c*k; Dd=4*c*(2*c+(1+c**2)*k); Lv=(c**2-1)**2*k**2/Dd
j2=(4*c+(3*c**2+1)*k)**2/(4*D2)   # D2 = d^2
G=j2+1-X-X-(1+Lv)
print('EC x c_d =',coeff(G,D2,c*(2*c+(1+c**2)*k)))
