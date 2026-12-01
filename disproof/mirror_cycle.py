"""The order-three quotient of the signed three-cycle and its two simple Jacobian factors."""
from mirror_planes import Pari, ROOT
from mirror_genus import Projection
from cartier_factors import branch_lengths, certify_integral, degrees, large_factors

def main():
    p=Pari();p.allocatemem(128<<20,512<<20,silent=True);p.default('nbthreads',1)
    x,y,t,b=map(p,('x','y','t','b'))
    G=(81*b**5+(-95*t**2+64*t+256)*b**4+(-28*t**4-148*t**3-214*t**2+132*t+250)*b**3+(92*t**6+72*t**5-82*t**4-160*t**3-22*t**2+144*t+96)*b**2+(-48*t**8+8*t**7+108*t**6+4*t**5-107*t**4-48*t**3+38*t**2+36*t+9)*b+8*t**10-8*t**9-20*t**8+16*t**7+25*t**6-8*t**5-22*t**4+9*t**2)
    f=p((ROOT/'refl/exceptional_cycle_plane.txt').read_text().replace('**','^'))
    # t=x+y+z and b=xy+yz+zx on the non-diagonal cycle.
    z=t-x-y;step=lambda a,b:a**2*(1+2*b-b*b-a*a)
    R=(step(x,y)-step(y,z)).polresultant(step(y,z)-step(z,x),y)
    R=(R/(3*x-t)).simplify();assert R.denominator()==1 and R.poldegree(x)==15
    assert G.poldegree(b)==5 and Projection(p,G,t,b).genus()==6
    for H,X,Y,prime,expect in ((G,t,b,19,[6]),(f,x,y,167,[1,1,2,2,12])):
        assert certify_integral(p,H,X,Y,prime)
        got=degrees(large_factors(p,H,X,Y,prime,lengths=branch_lengths(p,H,X,Y,prime)))
        assert got==expect;print(prime,got)

if __name__=='__main__':main()
