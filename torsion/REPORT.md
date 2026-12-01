# The marked antipodal pair and elliptic translations

No septuple was found. The reflection construction in section 7 leads to the same four-length square-means problem as section 6. For the labels $1,a,u,v$, the six pairwise means of squares and the additional mean $(a^2+u^2v^2)/2$ must be rational squares.

**Status convention.** In sections 1–7, **proved-by-hand** identifies a written derivation that remains unverified under the owner's formalization policy. **computational-unformalized** is written **computational, unformalized** throughout the report. It applies to the entire marked result, including any displayed equation, table or exclusion that depends on a computation. Only a checked Lean theorem qualifies a result for reuse. The generic ranks refer to function fields. Individual rational fibres can acquire additional generators.

### Results

- **proved-by-hand** — On the curve of a Diophantine triple, compatible abscissae lie in the coset $P_0+2E$. Compatibility of the marked antipode $-1/a$ tests $1-b/a$ and $1-c/a$. Rational halving of its point tests $c(a-b)$ and $b(a-c)$. The family $h^2=a^2+2$, $b,c=(a-1/a\pm h)/2$ has the compatible antipode and a point of order three. See sections 1 and 3 and the Lean targets `AntipodeMark` and `RegularFamily`.
- **proved-by-hand** — Section 7 reduces a pair of reflection orbits to two square tests in their abscissae. For two distinct original odd-multiple orbits the real-place argument gives lower bounds of 7 for each individual genus and 29 for the simultaneous genus. This is a geometric obstruction to low-genus families.
- **computational, unformalized** — The original surface has arithmetic rank one; the rational quadratic change $w^2=m^2-5$ has rank two. The specialization descent reports an index bound of 890,501 when exactly one of the two indices is divisible by three. The two auxiliary rational-point classifications and finite residue calculation entering that bound await formalization.

## 1. Correct marked group on one curve

**proved-by-hand** applies to the derivations in this section unless a result carries the computational label.

Fix a Diophantine triple $a,b,c$, put $h=abc$, and use the infinity origin on

$$E:\quad V^2=f(U)=(U+ab)(U+ac)(U+bc)=U^3+A U^2+B U+h^2.$$

The physical entry is $d=U/h$. Let $P_0=(0,h)$, $T_a=(-bc,0)$ and $S=(1,\sqrt{(1+ab)(1+ac)(1+bc)})$. The compatible points form $P_0+2E(\mathbb Q)$. Indeed, the three square classes of $U+bc,U+ac,U+ab$ at a common neighbour are those of $bc,ac,ab$, which are the classes at $P_0$. This also holds at a 2-torsion point using the standard extended Kummer map. In particular $T_a$ belongs to this coset when $-1/a$ is compatible. Halving $T_a$ in the actual group requires *both* $c(a-b)$ and $b(a-c)$ to be squares. Compatibility of $-1/a$ itself requires $1-b/a$ and $1-c/a$ to be squares. With that compatibility already in hand, halving is equivalent to $ab$ and $ac$ being squares, or $P_0\in2E(\mathbb Q)$.

**computational, unformalized** — For example $(a,b,c)=(1/12,-644/75,-333/100)$ occurs in an antipodal quintuple. Both differences required to halve $T_a$ are negative. PARI gives torsion $[2,2]$, rank $1$. The example in section 3 even has a rational point of order **three**. The coset formula is also the one printed in DKMS, §2, arXiv:1507.00569.

On this single curve, each additional vertex needs one more square beyond membership in the coset,

$$1-d/a=1-U/(ah)=\square.$$

**computational, unformalized** — Its double cover of $E$ has genus 2. Its two simple branch points lie above $U=ah$, where $f(ah)=h^2(1+a^2)(1+ab)(1+ac)\ne0$ for the configuration with only one antipodal pair. Pulling back along $P=P_0+[2]R$ gives genus 5, from eight simple branch points. The last three vertices are three rational points on this same marked cover satisfying the three pair conditions. These conditions have no general closure under addition.

### Which translations supply an edge

For $L=(w,v)$, join $P,-P-L,L$ by the line $V=mU+n$. The product of the abscissae is $n^2-h^2$. Thus $w=1$ gives an edge between $P$ and $P+L$. Moreover $S\in 2E$ by the ordinary split-cubic halving test at $U=1$, so these translations preserve the correct coset. At $P=T_a$ they give only one new abscissa, since $T_a+S$ and $T_a-S$ are negatives. Its physical value is

$$e=\frac{a-1/a-b-c}{1+bc}.$$

This is the chart operation $r=1/(Tts)$ up to the irrelevant sign of a label. If an unmodified DKMS orbit of order 3 contains any 2-torsion point, the other two abscissae coincide. Consequently a zero pair consisting of one fixed anchor and one exterior vertex cannot occur in an ordinary DKMS three-vertex orbit, even on a curve with 3-torsion.

Here is a direct difference test, consistent with the broader fixed-triple classification in rStation paper 20. If $w\ne0,1$, the desired square, up to the factor $h^{-2}$, is

$$U(P)U(P+L)+h^2=\big((v-mw)^2+(w-1)h^2\big)/w.$$

The quadratic on the $m$-line has two distinct roots. If its pullback to $E$, even after any further étale isogeny, has even divisor, both roots must ramify under the degree-two line projection. Each produces a tangent, with double abscissa $u$ satisfying $u^2=-h^2$. Complex conjugation gives the two abscissae $ih,-ih$. The two tangent points both double to $-L$, so they differ by nonzero rational 2-torsion. Translation by a root $e$ sends $u$ to $e+f'(e)/(u-e)$. Thus $e^2+h^2=f'(e)$. For $e=-bc$ this is $a=b+c+abc$, and the other cases are its permutations. It gives $1+ab=(1+b^2)/(1-bc)>0$, hence $bc<1$. Direct duplication at $ih$ gives $U(L)=bc/(bc-1)$ and $V(L)^2=b^4c^4/(bc-1)^3<0$, impossible for real $L$. For $w=0$, the product is linear in $m$ and has a simple pole at each of the distinct points above $m=\infty$. The identity difference gives $U^2+h^2$ with simple zeros. Thus the only constant translation differences giving a square identically are $\pm S$. Three distinct uniformly compatible translates require $3S=O$.

### Using both anchors in the fixed triple

Take the fixed triple $a,q=-1/a,c$, put $s=a+q$, and let $d$ vary. Here $h=-c$, $S=(1,0)=T_c$ lies over the reciprocal of the *third* entry, and its translation is exactly

$$M_c(d)=\frac{s-c-d}{1+cd}.$$

This is the free regular companion: $1+dM_c(d)=(1+ad)(1+qd)/(1+cd)$. It has order 2. For the full pair chart $d=x(\mu)=(a^2-\mu^2)/(a(1+\mu^2))$, it sends $\mu$ to $a/(\mu\mu_c)$ up to sign. By contrast the chart reciprocal $\mu\mapsto1/\mu$ sends $d\mapsto s-d$. Its free edge follows from $1+d(s-d)=(1+ad)(1+qd)$. It cannot be a translation on this fixed elliptic curve: a translation descending to an abscissa Möbius map is 2-torsion, and every nonidentity such translation has a finite pole. More explicitly, the reflection interchanges the anchor factors and changes the third factor by $1+c(s-d)=(1+sc)(1-cd/(1+sc))$.

**computational, unformalized** — Rational 8-torsion is realizable on these two-anchor triples. Put $r^2=1+ac$, $t^2=1-c/a$, with $r,t>0$. Shifting $Z=U-1$ gives $V^2=Z(Z+r^2)(Z+t^2)$. The positive half of $(0,0)$ has $Z=rt$. Its further halving is equivalent to $r/t=k^2$ with $1+k^2$ square, by the three abscissa differences. For the family $c=a-1/a$ with $a>0$ and $1+a^2$ square, take $k=a$. At $a=3/4$ PARI gives torsion $[8,2]$, rank 0. The doubled torsion acts by a group of order 4, but only its change by $S$ supplies a pairwise square identically. In this family the rank-zero torsion coset yields only the two anchors and zero: $P_0$ has order 4, $2P_0=S$, and belongs to the non-doubled order-4 pair. The same family can have positive rank, e.g. $a=8/15$.

**computational, unformalized** — For a triple $a,b,c$ with just one anchor, the stronger mark $T_a\in4E$ has the following exact, different criterion. Up to negating the tuple write $ab=r^2, ac=s^2, bc=t^2$ with $r,s,t>0$ and $1+r^2,1+s^2,1+t^2$ squares. The tuple is recovered as $a=rs/t, b=rt/s,c=st/r$. The two other half-differences are $p^2=s^2-t^2$ and $v^2=r^2-t^2$. These must be positive squares and $p/v=k^2$ with $1+k^2$ square. This is necessary and sufficient, by the same halving test. Ordinary nonzero inputs for this *specific mark* remain unresolved here. Equivalently, on $y^2=x(x+1)(x+k^4)$ one needs two non-2-torsion doubled abscissae $X_0<X_1$ with $X_1-X_0$ a square. Indeed translate by $X_0$ and rescale that difference to 1. This equivalent condition and a search directly in the $r,s,t$ criterion were tested on positive-rank fibres (scripts `eight.py` and `eight_marked.py`). No example was found. The exhibited two-anchor 8-torsion curves do not decide this stronger mark.

## 2. A fixed-fibre obstruction for the populated sextuple construction

**proved-by-hand** applies to the derivations in this section unless a result carries the computational label.

**computational, unformalized** — Here we can exclude a genus-one family even though the antipodal anchors themselves move. Use $\chi(u)=[1+u^2]$. Paper 75 §6.1 fixes $q\ne0,\pm1$, takes two magnitudes $p,w$ with $\chi(qp)=\chi(q/p)=\chi(qw)=\chi(q/w)=\chi(q)$, and sets $a=w/(pq)$. The additional condition is $\chi(a)=\chi(q)$. The four nonanchor labels are $ap,q,1/(pq),1/q$. Its published ordinary sextuple is checked with exact `Fraction` arithmetic in `known.py`.

**Proposition.** On any fixed rational $q$ fibre of this construction, there is no nonconstant ordinary sextuple over the function field of a rational or genus-one curve over $\mathbb Q$ having a rational point. This leaves isolated rational specializations and varying-$q$ constructions open.

Put $z=q^2>0$, $D=1+z$, and $E_z:y^2=f(x)=x(x+z)(x+1/z)$. The two individual-square equations for $p$ give the rational point $P$ with $x(P)=p^2$. Indeed $y(P)=p y_1y_2/(Dq)$ when $y_1^2=D(1+zp^2)$, $y_2^2=D(p^2+z)$. Likewise $x(Q)=w^2$. The coupling requires $D(x(Q)+z x(P))$ to be a square. It suffices to test divisor parity of this last function.

There is no nonconstant map from a genus-zero curve to $E_z$. For a genus-one source with a rational point, two nonconstant rational maps to $E_z$ have homomorphism parts in a rank-one group. This follows from $\operatorname{End}_{\mathbb Q}(E_z)=\mathbb Z$ and the isogeny to the source. Remove the common étale isogeny. Thus $P=nR+A$, $Q=mR+B$ on $E_z$, with coprime nonzero integers $n,m$. The map to the ordered pair is injective. Divisor parity descends through the removed étale map.

Write $x=x(P)$, $y=x(Q)$. At a common pole of $x,y$ the leading coefficients of $y+zx$ add, being proportional to $m^{-2}+zn^{-2}>0$. There is at most one common pole. The total pole degree is $2(m^2+n^2-e)$ where $e=0$ or $1$ counts that pole. The only finite branch-to-branch zero has $x=y=0$, since all other finite branch values are negative and $y=-zx$. There is at most one such point. Its order is exactly 2 since the quadratic coefficients at the common root add in the ratio $m^2+zn^2>0$. A zero with just one branched coordinate is simple.

At an unbranched zero of order $d\ge2$, use invariant derivatives and the identity $y'^2-z^2x'^2=(y'-zx')(y'+zx')$. The first factor is a unit, while $y'+zx'$ has order $d-1$. Substituting $y=-zx$ changes the other side only to order at least $d$. Hence $x$ is a root of multiplicity $d-1$ of

$$H(X)=m^2 f(-zX)-z^2 n^2 f(X).$$

This cubic has simple root 0. The other roots carry at most two multiplicities in total. At each, at most two ordered sign choices satisfy $y'=-zx'$, so their zero orders sum to at most 8, with at most 2 more from the common branch value. Consequently $m^2+n^2\le6$. Only equal multipliers or a $1:2$ ratio remain. This adapts the contact-counting method of rStation paper 20 to a sum of abscissae. The pole coincidences and branch calculation differ from its product setting.

For equal multipliers, use $Q=P+L$ up to reflection. With $u=x(L)\ne0$, multiply $x(P+L)+zx(P)$ by its conjugate at $-P$ and clear $(x-u)^2$. The resulting polynomial is

$$z^2x^4+2zu(1-z)x^3+((z+1)^2u^2+4(z^2+1)u+2z)x^2+2u(z-1)x+1.$$

Even divisor upstairs forces this polynomial to be a square over $\overline{\mathbb Q}$. Indeed the pushforward of an even divisor to the $x$-line is even, and it is the norm divisor. The cubic, linear and constant coefficients force the candidate $(zx^2+u(1-z)x-1)^2$. The quadratic coefficient then gives $(u+z)(u+1/z)=0$. These two possible translations carry a positive abscissa to a negative one, so they cannot give $w^2$ on a real ordinary fibre. $L=O$ gives $w=\pm p$ and a zero entry. The remaining case $u=0$ gives $w=\pm1/p$ and two equal entries.

For the $1:2$ case, the fast point is $2R+L$. If $L$ is neither $O$ nor $(0,0)$, there is no common pole or common branch zero, so pole degree 10 exceeds the smooth contact bound 8. If $L=O$, duplication forces even parity of the quartic

$$(x^2-1)^2+4zx f(x).$$

It is nonzero at all three finite branch values of $x$. Its linear coefficient vanishes but its cubic coefficient is $4z(z+1/z)\ne0$, so it cannot be a square. For $L=(0,0)$ translation sends $x$ to $1/x$. After removing a factor $x$ (which has even divisor) and a square denominator the quartic is

$$z(x^2-1)^2+4(x^2+(z+1/z)x+1).$$

It is nonzero at all three finite branch values, has zero cubic coefficient and nonzero linear coefficient. This also fails. Interchanging the fast and slow maps replaces $z$ by $1/z$.

If $p$ alone is constant, the only nonzero possibilities for the zero of $x(Q)+zp^2$ to branch are $p^2=1$ or $1/z^2$. Each repeats a label. If $w$ alone is constant the corresponding possibilities $w^2=1$ or $z^2$ also repeat a label. This exhausts the fixed-$q$ pencil.

**computational, unformalized** — Over the rational function field $\mathbb Q(q)$, the same fibre is isomorphic to $y^2=X(X+1)(X+q^4)$. Its minimal elliptic K3 surface has $I_8$ at $0,\infty$ and four $I_2$ fibres at $q^4=1$. These account for Euler number 24 and give trivial-lattice rank $2+2(8-1)+4(2-1)=20=h^{1,1}$. The geometric generic rank is therefore zero. An ordinary rational pencil needs a nontrivial base change in $q$. At $q=2$ the specialization has torsion order 8, and generically the four nonzero torsion ordinates have $x=\pm1$ in the $E_z$ normalization. Thus no ordinary $p$ is already available over $\mathbb Q(q)$.

## 3. A rational 3-torsion family with one compatible antipode

**proved-by-hand** applies to the derivations in this section unless a result carries the computational label.

Let $s^2=a^2+2$, so $k=a+s$ gives $a=(k-2/k)/2$. Take

$$b=(a-1/a+s)/2,\qquad c=(a-1/a-s)/2.$$

**computational, unformalized** — Exclude poles, zeros and collisions. The four numbers $a,-1/a,b,c$ are compatible: $b+c=a-1/a$, $bc+1=1/(4a^2)$, $1+ab=(a+s)^2/4$, $1+ac=(a-s)^2/4$, and the remaining two radicands are the latter two divided by $a^2$ in reverse order. Substituting $b+c=a-1/a$ in the DKMS 3-division criterion gives $-(bc+1)^2(4a^2(bc+1)-1)=0$. Thus $S$ has exact order 3. With $S=(1,-1/(4a))$ the tangent at $P_0$ goes through $S$, so $2P_0=-S$ and $3P_0=T_a$. At $k=3$ the triple is the published $7/6,15/14,-16/21$ with PARI torsion $[6,2]$ and rank 1.

**computational, unformalized** — The positive-rank specializations yield entire DKMS sextuple families on $P_0+2E$. Their designated seventh is $-1/a$. Over $\overline{\mathbb Q}(k)$ the generic rank of $E$ itself is 0. To see this, scale the three roots of its monic equation by $4k^2(k^2-2)^2$. Their pair differences are $-16(k^2-1)$, $(k^2-2)^3(k^2+2)$ and $k^6(k^2-4)$. The minimal surface has fibres $I_{12}$ at $0,\infty$, $I_6$ at $k^2=2$, and $I_2$ at $k^2=1,4,-2$. Each fibre follows from the collision of just two integral roots, also after the local scaling at infinity. Their Euler numbers sum to 48 and their trivial lattice has rank $2+48-10=40=h^{1,1}$. Thus extracting nontorsion sections needs a base change or a rank-jump specialization.

### Pair of exterior points: exact genus-5 model and a rank-zero obstruction

For a degenerate sextuple of shape $a,-1/a,b,c,d(P),d(P+S)$, write $K=ah=1/4-a^2$, $m_0=a-1/(2a)$ and $s_0=-1/(4a)$. The line through $S,P,-P-S$ has slope $m$. Its other two abscissae $U_1,U_2$ satisfy $U_1+U_2=m^2-A-1$ and $U_1 U_2=(s_0-m)^2-h^2$. Both $1-U_i/K$ must be squares. Set

$$g=K^2-K(m^2-A-1)+(s_0-m)^2-h^2,\quad \beta=1-K,\quad \alpha=2\beta m_0-2s_0.$$

The tangent at $P_0$ gives $g(m_0)=K^2$. Parametrize its conic by $\sqrt g=K+t(m-m_0)$, $L=t^2-\beta$, $m-m_0=(\alpha-2Kt)/L$. If the two new roots are $v_i^2=1-U_i/K$, then, choosing product sign appropriately, $L^2(v_1\pm v_2)^2=F_\pm(t)$, with

$$F_+=-\frac{(4a^2+4at+1)(-4a^4-4a^3t-5a^2+4t^2-2)}{4a^2},$$
$$F_- = \frac{(2at-1)(2a^2+2at+1)(2at+2t^2-1)}{2a^2}.$$

**computational, unformalized** — Conversely a point on both square covers returns $v_1,v_2$, the two rational abscissae, and the line supplies their ordinates. Check $P\in P_0+2E$ and entry distinctness at the end. The exceptional tangent yields zero twice and a vertical chord lies in the kernel orbit. At ordinary parameters the cubic and quartic are squarefree with disjoint branch loci, including infinity on the cubic side, giving genus 5 by Riemann–Hurwitz. An overlapping branch would make $U_1=U_2=K$, whence a point at $U=K$ doubles to $\pm S$. All halves of $\pm S$ are rational (use 3-torsion and full rational 2-torsion). But $f(K)=h^2(1+ab)(1+ac)(1+a^2)$ is nonsquare: squares $a^2,1+a^2,2+a^2$ would give congruent number 1. Alternatively check the displayed polynomials directly.

**computational, unformalized** — The elliptic curve $Y^2=F_+(t)$ becomes $Y^2=X(X+16)(X+k^8)$ after translating one root and scaling. It has exactly $[4,2]$ rational torsion for every ordinary rational $k$. A further halving would require $1+k^4/4$ square. The curve $v^2=k^4+4$ maps to $Y^2=X^3+4X$ by $(X,Y)=(k^2,kv)$; PARI reports rank 0 with torsion abscissae $0,2$, and 2 is not a rational square. On $F_+$, the finite 2-torsion roots give $v_1=-v_2$, hence repeated physical entries. The two order-4 abscissae are $t=-a-1/(2a)$ and $t=-a$. The first gives $m=m_0$. At the second, $F_-$ is a square only if

$$Y^2=k^4-2k^2+4.$$

**computational, unformalized** — This maps via $(X,Z)=(k^2,kY)$ to $Z^2=X(X^2-2X+4)$ of rank 0 and torsion $\{O,(0,0)\}$, again by PARI 2-descent. Hence **every** ordinary two-point lift needs nontorsion on $F_+$, even at positive-rank specializations. For example at $k=3$, $F_+$ has rank 0; that whole fixed DKMS orbit family cannot even contribute two exterior vertices to the antipodal sextuple. This instance also follows from the rank-zero fixed-label criterion of rStation paper 153. `two_orbit.py` implements the explicit two-square curve. Its bounded nontorsion checks gave no ordinary sextuple.

### All three exterior points: a genus-two necessary condition

This construction works for any split DKMS curve with $S$ of order 3. Quotient by $\langle S\rangle$ using Vélu's abscissa

$$\phi(U)=U+\frac{2f'(1)}{U-1}+\frac{4f(1)}{(U-1)^2}.$$

If $U_i$ are the three orbit abscissae and $X'=\phi(U_i)$, they are the roots of $(U-X')(U-1)^2+2f'(1)(U-1)+4f(1)$. Write $e_i=-bc,-ac,-ab$ and $e_i'=\phi(e_i)$. The quotient elliptic curve is $Y'^2=\prod(X'-e_i')$. Taking the product of the three square conditions gives

$$\prod_i (1-U_i/K)=\frac{(K-1)^2}{K^2}\frac{\phi(K)-X'}K.$$

Put $d_i=\phi(K)-e_i'$. Every admissible seventh therefore supplies a point on

$$C:\quad Y'^2=\prod_i(d_i-Kz^2),\qquad X'=\phi(K)-Kz^2.$$

**computational, unformalized** — The $d_i$ are distinct and nonzero in the whole ordinary family above. A zero would give a point at $U=K$ whose double is in $\langle S\rangle$; all such points are rational, contrary to $f(K)$ being nonsquare. Thus $C$ has genus 2. Each finite nonzero $z$ also supplies a point on the complementary elliptic quotient

$$E^*:\quad W^2=\prod_i(V-KH/d_i),\qquad H=d_1d_2d_3,\qquad V=H/z^2.$$

This follows by setting $w=Y'/z^3$ and scaling the cubic in $1/z^2$ to be monic. The two sign involutions split $\operatorname{Jac}(C)$ up to isogeny as $E'\times E^*$. The norm condition is necessary. Surviving points must split in the degree-three isogeny fibre and pass the three original square checks.

**computational, unformalized** — For $k=8/3$, $a=23/24,b=56/69,c=-165/184$. The minimal models (PARI $[a_1,a_2,a_3,a_4,a_6]$ order) have

| Curve | Minimal model | Rank interval |
|---|---|---|
| $E'$ | $[1,0,0,-49610909156,-4206755525754864]$ | $[1,1]$ |
| $E^*$ | $[1,0,0,-85853484929318130,7937321384397743257191300]$ | $[0,0]$ |

**computational, unformalized** — Consequently $C$ has Jacobian rank 1. Enumerating *all* torsion in $E^*(\mathbb Q)\simeq\mathbb Z/2\times\mathbb Z/4$ gives the following finite candidate $z^2$ values:

$$\frac{26289379600}{3419798263},\quad -\frac{264037491025}{845667256179},\quad \frac{291761427582625}{2674972552372517},\quad \frac{163788625}{488542609},\quad -\frac{2576273049}{26869843495}.$$

**computational, unformalized** — None is a rational square. Neither $H$ nor $-K=385/576$ is a square, excluding $z=0$ and both points at infinity. Hence $C(\mathbb Q)=\varnothing$ and the whole published rank-one DKMS family at this specialization fails to attach $-24/23$. The five elliptic factors from triples and the four-factor product of the fixed antipodal quadruple have ranks $2,1,1,1,1$; the exclusion uses the orbit relation.

**computational, unformalized** — The same unbounded torsion enumeration reports $C(\mathbb Q)=\varnothing$ at all 18 following values of $k$; the full triples and projector ranks are in `certificates.log`.

$$8/3,11/4,13/2,13/4,13/5,13/7,13/10,14,17,17/10,19,19/9,19/12,19/15,19/16,19/17,20/7,20/9.$$

**computational, unformalized** — Every source elliptic curve has positive rank, three of them rank 2. The bounds on parameter height were used to select these families; the resulting exclusion within each selected family has no point-height bound. `quotient.py` constructs the curves and `certify.py` enumerates torsion and checks rational squares. Four or five lines of Python suffice to repeat one case: import `cert` from `certify`, then `cert(Fraction(8,3))` returns the exact five fractions and the two exceptional-point checks.

**computational, unformalized** — A further bounded check used 51 specializations with both elliptic rank lower bounds positive. `orbit_search.py 10000 2` searched the direct genus-two abscissae to height $10^4$ and the complementary elliptic combinations with coefficients up to 2 on the PARI-returned generators, plus torsion. Only $k=10/3$ and $13/6$ returned a finite square $z^2$ in those checks. The degree-three fibres factored as $(41U-91)^2(100U-91)$ and $(97U-266)^2(169U-133)$ up to constants, so both orbits repeat an entry. Outside these bounds the search makes no assertion for those positive-rank complementary quotients.

### Why the genus-two norm cannot degenerate to genus one for another marked DKMS triple

**computational, unformalized** — In fact the same norm has genus 2 for *every* ordinary DKMS triple $a,b,c$ with $-1/a$ compatible and all three original pair radicands nonzero. Here $K=a^2bc$. First $K=1$ would make $1+ab$ and $1+ac=1+1/(ab)$ both squares, thus $ab>0$ a square and $a,c,b$ of the same sign. With $a>0$ after overall negation, write $ab=r_0^2, ac=1/r_0^2$. In the DKMS case take $r=\sqrt{1+ab}>0$, $s=\sqrt{1+ac}>0$, $t=\sqrt{1+bc}>0$. Then $1/r^2+1/s^2=1$. The signed order-three condition gives $1/t^2=1\pm2/(rs)$, and $bc=1/a^2$ gives $1/t^2=a^2/(1+a^2)<1$. Thus $1+a^2=rs/2$. Since $b,c<a$ by antipodal compatibility, $rs<1+a^2$, a contradiction. This deals with the pole in $\phi(K)$.

If $d_i=0$, a point $H$ above $U=K$ doubles into $\langle S\rangle$. It cannot be 2-torsion since $f(K)\ne0$. Therefore $H=J\pm S$ for some $J\in E[2]$. The case $J=O$ would give $K=1$. For $J=T_a$, the formula for translation by $-bc$ gives $(1+a^2)(1+bc)=(a-b)(a-c)$, equivalently $(1+ab)(1+ac)=0$. For $J=T_b$, translation instead gives $(1+ab)(1+ac)=(b-a)(b-c)$. The final possibility interchanges $b,c$.

Take $a>0$ after overall sign, write $d^2=1+a^2$ and use signed roots $r^2=1+ab$, $s^2=1+ac$, $t^2=1+bc$ with $1/r+1/s=1/t$. Eliminating $c$ from the $T_b$ identity gives $t^2=(a-b)^2/d^2$ and $k^2=(s/r)^2=(b-a)/(bd^2)$. Here $b<0$, because $b<a$ and $k^2>0$. Consequently $b=a/(1-d^2k^2)$ and $r^2=d^2(1-k^2)/(1-d^2k^2)>0$, whence $|k|>1$. Inserting $t^2=r^2 k^2/(1+k)^2$ with $k=s/r$ gives $2a^2k^2=(k-1)^2(k+1)$, so $k>1$. It also gives $r^2=2d^2/(k+1)$, hence $s^2=2k^2d^2/(k+1)>d^2$. But $c<a$ requires $s^2=1+ac<1+a^2=d^2$. This excludes every repeated branch value, and explains why the degree-six model has six distinct geometric roots even outside the displayed regular subfamily.

## 4. A populated higher-genus construction and the seventh condition

**proved-by-hand** applies to the derivations in this section unless a result carries the computational label.

**computational, unformalized** — The published sextuple in paper 75 gives an explicit curve through an ordinary point of the fixed-$q$ construction in section 2. This example records the cost of the two missing conditions on its proposed seventh vertex. Write $q=5/16,z=q^2,D=1+z$, $p_0=945574/150625$, $w_0=493/350$. Let $P_0,Q_0\in E_z(\mathbb Q)$ have abscissae $p_0^2,w_0^2$ and positive ordinates. Then $L=Q_0-P_0$ has infinite order, with

$$x(L)=2257515482395761/357457632902500.$$

Let $R$ vary on $E_z$, put $P=P_0+2R$, $Q=P+L$, and write $X=x(P)=p^2$, $Y=x(Q)=w^2$. The individual fibre-root square classes agree with their values at $R=O$ by 2-descent. Explicitly one can take $p=p_0 n_2/n_1$ where $n_1,n_2$ are the intercepts of the two lines through $(P_0,R)$ and $(P_0+R,R)$, respectively; the same formula with $Q_0$ gives $w$. This uses the intercept product identity for the cubic with constant term zero. The following covers give explicit rational formulas for the entries over their function fields:

* **computational, unformalized** — $C_6$ adjoins $\sqrt{D(Y+zX)}$ to $\mathbb Q(E_z)$ in parameter $R$. Put $a=w/(pq)$, take the anchors $a,-1/a$ and the four labels $ap,q,1/(pq),1/q$. At $R=O$ this recovers the known ordinary sextuple, whose fifteen roots were checked exactly.
* Its candidate seventh label $q/p$ is compatible exactly when additionally $D(Y+z^3)$ and $D(z+XY)$ are squares, away from the poles and collisions. These conditions are the classes of $q^3/w$ and $pw/q$ from direct pair substitution. Together they define $C_7$ over $C_6$.

**computational, unformalized** — The normalized genera are **9 and 81**, respectively. Here is a short exact calculation. On the elliptic curve in the variable $P$, before the pullback by doubling, put $u=x(L)$, $X=x(P)$, $Y=x(P+L)$, $Y_-=x(P-L)$ and $A=z+1/z$. Then $YY_-=M/K_0$, $Y+Y_-=J/K_0$ where

$$M=(uX-1)^2,\quad K_0=(X-u)^2,\quad J=2(uX^2+u^2 X+2AuX+X+u).$$

**computational, unformalized** — The norms of the three radicands, with square constants and pole denominators removed, have numerators $M+zXJ+z^2X^2K_0$, $M+z^3J+z^6K_0$, and $X^2M+zXJ+z^2K_0$. At the stated $u$, PARI verifies squarefree degrees $4,2,4$, mutual coprimality and coprimality with $X(X+z)(X+1/z)(X-u)$. Thus the functions have $4,2,4$ simple geometric zeros respectively, disjoint, and only even poles. The double cover for the first radicand has genus 3 over $P$. The eightfold cover for all three has genus $1+8(4+2+4)/4=21$. Pulling back by $P_0+[2]R$ is étale of degree four, giving $1+4(3-1)=9$ and $1+4(21-1)=81$; the nonempty disjoint branch sets also ensure connectedness after pullback. `populated_curve.py` verifies the coefficients, coprimality and the order of $L$. This supplies an explicit populated high-genus curve, hence only finitely many rational sextuples on this fixed slice. It supplies no ordinary genus-zero or genus-one family.

**computational, unformalized** — For an unrestricted seventh to that same fixed sextuple, the necessary genus-two product curve $y^2=\prod_{i=1}^6(1+a_i x)$ has just $x=0,-6713/4820,4820/6713$ in PARI's search with rational abscissa height at most $10^5$. The anchor-label genus-four product quotient returned only $\mu=\pm4820/6713$ to the same bound. This is a bounded computation and leaves arbitrary-height extensions open. `known.py` implements both. An exact check of the twelve different positive class representatives and reciprocals furnished by the six-set itself gives just this sextuple up to overall negation, using `reanchor.py`.

### The full sextuple's genus-two Jacobian

**computational, unformalized** — For the necessary six-factor product curve of the actual known sextuple, its Jacobian $J$ is $\mathbb Q$-simple and

$$J(\mathbb Q)_{\mathrm{tors}}\simeq (\mathbb Z/2)^3\times\mathbb Z/4,\qquad 1\leq\operatorname{rank}J(\mathbb Q)\leq 3.$$

**computational, unformalized** — These statements concern the direct six-factor curve. Paper 152's rank 68 refers to the different, full individual-root cover of a five-set. Moving the branch point $-1/c$ to infinity, translating, and scaling by a square gives $Y^2=\prod_i(X-r_i)$ with the five integer roots

$$-249816363671875,\ -92388336844375,\ 0,\ 9595230932648361,\ 19345753867300861.$$

**computational, unformalized** — At the good prime $59$ the irreducible Frobenius polynomial is $X^4+70X^2+3481$, giving the computational simplicity criterion over $\mathbb Q$. The Jacobian orders at the good primes $47,59,67$ are $2304,3552,4480$ with gcd 32. Their distinct primes of good reduction give the torsion bound 32 (in particular none of these three primes can divide the rational torsion by reduction at the other two).

**computational, unformalized** — For the rank bound, use the split odd-degree 2-descent. Evaluating $X-r_i$ gives five squareclasses with square product, supported at signs and primes in $S=\{2\}\cup\{p:p\mid r_i-r_j\text{ for some }i\ne j\}$. There are 26 finite primes, so the four independent global coordinates have dimension 108 before imposing local conditions. A Weierstrass point takes value $\prod_{j\ne i}(r_i-r_j)$ in its exceptional coordinate. The program constructs local Kummer classes of Weierstrass points and of divisor classes from locally soluble integral abscissae. At every place the span attains the *full* target dimension, 4 at odd bad primes, 6 at 2 and 2 at infinity. The good odd prime conditions are the unramified conditions already built into the global domain. The 101 independent resulting linear constraints give $\dim\operatorname{Sel}^2(J)=7$ and rank at most 3. The image of the rational Weierstrass subgroup $J[2]$ has dimension 3 in this Kummer map, so one nontrivial 2-torsion point is divisible by 2 over $\mathbb Q$. This, together with the torsion bound, gives the stated torsion group.

**computational, unformalized** — The physical point $(0,1)$ gives a non-Weierstrass point $P$ on the odd-degree curve. Its class $[P-\infty]$ has infinite order: all rational torsion has exponent at most 4, and $L(4\infty)$ consists of polynomials in $X$ of degree at most 2. Such a polynomial cannot have an order-four zero at a single non-Weierstrass point. The rank-one hypothesis needed for ordinary Chabauty remains unproved.

**computational, unformalized** — One simple Richelot filter cannot narrow the Selmer bound here. For each of the 15 pairings of the six branch points, including infinity, consider the Selmer classes with equal coordinates within each pair (the coordinate at infinity is normalized to 1). Twelve pairings allow only the identity. Each of the remaining three allows a single nonidentity class, and each of those is already in the span of $J[2]$ and $[P-\infty]$. Thus those pair-equality projections leave no unknown classes eligible for a further lift by the corresponding dual isogeny. `selmer.py` and `known_jacobian.py` independently report the local dimensions, global row rank, torsion, simplicity, and the 15 finite Kummer calculations.

**computational, unformalized** — On the explicit signed rational section of paper 75 §6.4, the three previously unpaid edge tests are themselves high-genus. After $x=t/16$ and removing rational square factors, their radicands have squarefree degrees $40,52,48$ respectively in the order $(4,7),(5,6),(5,7)$. Each even polynomial has one irreducible factor over $\mathbb Q$. The individual genera are $19,25,23$ and the $x^2$ quotients have genera $9,12,11$. This gives a computational finiteness argument for ordinary rational parameters for each one-edge completion on that specific rational section. `signed.py` uses the section printed in the paper.

## 5. What a genuine order-eight curve supplies

**proved-by-hand** applies to the derivations in this section unless a result carries the computational label.

**computational, unformalized** — In the two-anchor family $c=a-1/a$ of section 1, put $t=c^2$, $h=-c$. The monic equation is $V^2=U^3+(t-1)U^2-2tU+t$. The divisible order-4 point $R=(2,a+1/a)$ doubles to $S=(1,0)$ whenever $1+a^2$ is square. The coset $P_0+2E$ is preserved by translation by $R$. At $a=8/15$, a rank-one point is $G=(-161/200,52003/24000)$. $P=P_0+2G$ and $P+S$ give the exactly verified quintuple

$$8/15,\ -15/8,\ -161/120,\ 18810/38809,\ -75240/54289.$$

**computational, unformalized** — Varying $P=P_0+2nG$ gives infinitely many such quintuples. The natural torsion proposal adds $d(P-R),d(P),d(P+R)$ to the fixed triple; the two exterior ends already form an $S$ edge. The remaining two square conditions $1+d(P)d(P\pm R)$ have product equal, up to a rational-function square, to

$$N(U)=4U^4+8tU^3+(5t^2-4t)U^2-8t^2 U+4t^2.$$

**computational, unformalized** — This follows from the symmetric sum and product of $U(P+R),U(P-R)$ in the chord formula. Its discriminant is $256t^6(t+4)^3(25t+36)$, so the necessary quotient $v^2=N(U)$ is always genus 1. At $a=8/15$ its rank is exactly 3, with torsion order 2. PARI's rational-point search found 12 quartic abscissae of height at most $10^4$; none decoded to an ordinary sextuple. This bounded search does not exhaust the elliptic points.

**computational, unformalized** — The seventh member from the same four-cycle would be $d(P+S)$. In this model $U(P+S)=U/(U-1)$. Let $N_s(U)=(U-1)^4N(U/(U-1))$. The resultant of the two quartics is $512t^{10}(t+2)(t+4)^5$, always nonzero for ordinary rational $a$. Thus four-cycle closure requires two disjoint square conditions even at the norm level. More precisely, on $E$ the four adjacent-edge functions have four simple zeros each and pairwise disjoint zero sets. For the pair through $P$, its norm $N$ is squarefree and avoids every branch point of the abscissa map: $\operatorname{Res}(N,f)=t^4(t+2)^2(t+4)^2$. Also $N(2)=8(t+2)(t+4)$ excludes the cleared denominator. Translation gives the other pair. The resultant separates the two pairs. The poles have even orders. Accordingly the double-square cover supplying a sixth has genus 9 and the four-square cover supplying the cyclic seventh has genus 65. Enforcing the coset identically via $P=P_0+2Q$ gives genus 33 and 257. These are genera of the full individual-root curves on the specified base; the lower-genus norm quotients lose information. `four_orbit.py` checks the polynomial certificates and the numerical example.

## 6. The self-complementary neighbour

**proved-by-hand** applies to the derivations in this section unless a result carries the computational label.

There is one useful case where an arbitrary sixth, if found, immediately gives a seventh. Take $a>0$, $\chi(a)=2$, $a\ne1$, and the midpoint $m=(a-1/a)/2=x(1)$. Let $u,a/u$ belong to $H=\{t>0:(1+t^2)/2\text{ is a square}\}$. Use the five-set

$$a,\quad -1/a,\quad m,\quad x(u),\quad x(a/u),$$

**computational, unformalized** — with distinct nonzero entries. The involution $v\mapsto a/v$ on labels is the regular companion attached to $m$, and preserves every edge simultaneously in this marked configuration. A new label $v$ extends the five-set precisely when all four numbers $(v^2+d^2)/2$, $d\in\{1,a,u,a/u\}$, are squares. The two new labels $v,a/v$ then join each other and the whole five-set. The fixed-point exception would require $a=v^2$. From $a\in H$ this gives $1+v^4=2w^2$, mapping to $Y^2=X^3+4X$ by $X=2v^2,Y=4vw$. Its rank-zero torsion forces $v=1$, contrary to $a\ne1$. A collision of the partner with the five-set forces $v$ to be already used or zero. Hence every ordinary new extension of one of these five-sets gives **seven**.

**computational, unformalized** — Equivalently one needs $1,a,u,v$ such that all six pairwise arithmetic means of their squares are rational squares, together with $(a^2+u^2v^2)/2$ square. This is a homogeneous test on four integers after clearing the common scale, where the last test compares the two products in the chosen partition. The first six conditions alone gave no primitive four-integer set with maximum at most 40,000, by generating all pairwise representations using primitive Pythagorean triples. The same search found 31 primitive triangles in that range. A populated quintuple example uses $(a,u)=(329/89,191/89)$. Bounded search results here concern only this symmetric construction.

**computational, unformalized** — At fixed $a,u$, the exact four quadratic conditions on $v$ have independent square classes and eight distinct branch points, hence genus 17. A useful lower quotient uses $Z=v^2+a^2/v^2$, for which $Z-2a$, $Z+2a$, $Z+1+a^2$ and $Z+u^2+a^2/u^2$ must all be squares. They give a genus-5 curve and four simple elliptic projections by taking the product of three branch factors. `midpoint.py` implements the integer-pair parametrization and these projections. The 90 fibres tested from 30 primitive triangles gave no rank-zero projection among these four. A second search generated neighbours on $Y^2=X(X+1)(X+a^2)$ in the appropriate coset, using a box of coefficients from $-3$ to $3$ on the PARI-returned generators for 75 values of $a$. It returned no ordinary four-clique in that box. Neither search determines the rational points on the genus-17 curves.

## 7. The moving reflection surface (CONTEXT fact 9)

**proved-by-hand** applies to the derivations in this section unless a result carries the computational label.

**computational, unformalized** — **For every pair of distinct generic rational reflection orbits, both individual residual covers have genus at least 7 and their simultaneous cover has genus at least 29.** The generic arithmetic rank is exactly one. A rational quadratic change of parameter raises it to exactly two. An elliptic change of parameter gives a different family with explicit residual covers of genera 13, 9 and 41. These statements allow isolated rational parameters.

### The full generic group

**computational, unformalized** — Write $f=2m/(1-m^2)$, $s=4m(1-m^2)/(1+m^2)^2$, $k=(m^4-6m^2+1)/(1+m^2)^2$, $z=s^2=1-k^2$. On $E:Y^2=(X-1)(X^2-z)$ let $P=(0,s)$, $S=(1,0)$. The physical entry is $(z-X)/(sk)$. A monic integral model has roots $A=(1+m^2)^2$, $B=4m(1-m^2)$ and $-B$. Its singular fibres are $I_2$ at $0,\pm1,\infty$ and $I_4$ at the four roots of $m^2\pm2m-1$. In each case two roots collide with intersection multiplicity one or two, respectively. At infinity rescale the abscissa by $m^4$. The points above $m=\pm i$ are smooth on this model. The fibre Euler numbers give $\chi(\mathcal O)=2$. This is a K3 surface, and Shioda–Tate bounds its geometric rank by $20-2-4-12=2$.

**computational, unformalized** — The section $P$ meets the nonidentity components of the four $I_2$ fibres only. Its height is $4-4/2=2$. The section $J=(-1,k\sqrt{-2})$ meets identity components at every singular fibre and has height 4. Both are integral on the model and disjoint from the zero section. Conjugation of the constant $\sqrt{-2}$ fixes $P$ and negates $J$. This is the proposed geometric-rank-two and rational-rank-one argument.

**computational, unformalized** — Both $1+s$ and $1-s$ are squares over $\mathbb Q(m)$, hence $S$ has rational halves. The good specialization at $m=2$ has PARI torsion $C_2\times C_4$, bounding the generic torsion by specialization in residue characteristic zero. The free section is primitive. Heights belong to $\frac14\mathbb Z$, so $P$ could have index at most two modulo torsion. In the split Kummer coordinates in order $1,s,-s$, the classes of $P$ and $T_s=(s,0)$ are $(-1,-s,s)$ and $(-1,-2s,2s)$. Their ratio contains the nonsquare constant 2. The class of $S$ is trivial, and the first coordinate of a rational half of $S$ is $\pm k$ modulo squares, nonconstant and nonsquare even up to sign. These classes rule out index two. Consequently

$$E(\mathbb Q(m))=\mathbb Z P\ \oplus\ C_2\times C_4,\qquad
P+2E(\mathbb Q(m))=\{(2j+1)P+\epsilon S\}.$$

**computational, unformalized** — Taking abscissae identifies opposite multiples, and translation by $S$ exchanges the two members of the same reflection orbit. The orbit of $P$ gives $\tau$ and zero, so different usable orbits correspond exactly to odd integers $3\le n<l$.

### A genus obstruction for every pair of generic sections

Put $u=U_n=X(nP)$, $v=U_l=X(lP)$. Both functions are in $\mathbb Q(z)$, since changing the sign of $s$ negates $P$. The residuals in the question have the same square classes as

$$A_{nl}=1-u-v+uv/z,\qquad B_{nl}=1-uv/z.$$

The omitted denominator for both is $1-z=k^2$. These formulas and multiplication on the displayed cubic give the residual polynomials for arbitrary indices by taking the squarefree part of numerator times denominator. To prove a uniform bound, continue the real family to $s>1$. Its bounded oval has abscissae in $[-s,1]$ with upper endpoint $S$. Measure the Abel integral from $S$ to $P$ as a fraction of a full real period, choosing the sign so that
$$
\theta(s)=\frac{\int_0^1 ((1-X)(s^2-X^2))^{-1/2}\,dX}
 {2\int_{-s}^1 ((1-X)(s^2-X^2))^{-1/2}\,dX}.
$$
Here $0<\theta<1/2$. It tends to $1/2$ as $s\to1^+$, since the divergent integral near $X=1$ occurs in numerator and denominator and the integral from $-s$ to zero stays bounded. It tends to zero at infinity: the numerator is $O(1/s)$ and the denominator is $\gg 1/\sqrt{s}$ by integrating over $[-s/2,-s/4]$. On this oval the abscissa decreases strictly as the distance from $S$ in the circle parameter runs from zero to $1/2$. For odd $j$ the distance for $jP$ is $\|j\theta\|$ because $jS=S$.

By continuity take $\theta=(l-1)/(2l)$. Then $lP=S$ and $\|n\theta\|=(l-n)/(2l)<\theta$, so $u>0$. At that parameter $A_{nl}=-u(1-1/z)<0$. Near $s=1$, $A_{nl}>0$: $P$ specializes to a smooth point of the nodal cubic, hence each odd multiple stays in its smooth group, with finite abscissa strictly below 1. Explicitly, if $(1+\sqrt2)^j=a_j+b_j\sqrt2$ for odd $j>0$, the nodal parameter $(Y/(X-1)-\sqrt2)/(Y/(X-1)+\sqrt2)$ gives $U_j(1)=1-1/b_j^2$. At infinity $U_j\to1-j^2$, giving $A_{nl}\to n^2+l^2-1>0$. For the limit write $s=t^{-2}$, $X'=t^2X$, $Y'=t^3Y$. The smooth model is $Y'^2=(X'-t^2)(X'^2-1)$, and $P=(0,t)$ tends to $S=(t^2,0)$. Multiplication by an odd $j$ fixes $S$ and multiplies the first-order parameter $Y'$ by $j$. Substitution gives the asserted abscissa limit.

The real bounded oval has no poles on $s>1$. Thus there are at least two distinct roots of odd multiplicity of $A_{nl}$ on $1<z<\infty$. The degree-eight map $m\mapsto z$ has branch values $0,1,\infty$ only (ramification partitions $2^4,2^4,4^2$). Both roots have eight distinct preimages each. Riemann–Hurwitz gives genus at least 7 for the first double cover and hence rules out every rational or elliptic family of simultaneous completion from any two distinct original sections, including after arbitrary further base change of these same sections.

The other residual has its own branch points on the negative $z$-axis. Put $z=-h^2$ with $h>0$ and take the connected real twist $y^2=(1-X)(X^2+h^2)$, where $P=(0,h)$. Use $\theta$ again for the arc from $S$ to $P$. Its integral expression now has numerator $\int_0^1((1-X)(X^2+h^2))^{-1/2}\,dX$ and denominator twice the same integral from $-\infty$ to 1. The two halves on either side of zero have the same leading logarithmic divergence as $h\to0^+$, giving $\theta\to1/4$. At infinity the same estimates as before give $\theta\to0$. The abscissa decreases from 1 at distance zero to $-\infty$ at distance $1/2$, the origin of the elliptic curve. The point $P+S$ has abscissa $z=-h^2$ at distance $1/2-\theta$.

Let $g=\gcd(n,l)$ and solve $|nj-kl|=g$ with $g<j<l/2$. To see that this is always possible, write $n=gN,l=gM$ and choose $0<j_0<M/2$ with $Nj_0\equiv\pm1\bmod M$. For $g=1$, $j_0=1$ would force $n=1$ or $n=l-1$, both excluded. For $g>1$ take $j=(g-1)M/2+j_0>g$ as $M\ge3$. The parity of $g$ gives opposite parity for $j,k$. Take $\theta=j/(2l)$ by continuity. If $j$ is even, $lP=S$ and $\|n\theta\|=1/2-g/(2l)>1/2-\theta$. Thus $u<-h^2$ and $B_{nl}=1+uv/h^2<0$. If $j$ is odd, $lP=O$ and $\|n\theta\|=g/(2l)<\theta$, giving $u>0$. Near this pole $v$ tends to $-\infty$ and $B_{nl}<0$ again. At both endpoints $z=0,-\infty$ the residual tends to 1. Thus $B_{nl}$ has at least two distinct odd branch places on $z<0$.

On $z>1$ both abscissae lie in $[-s,1]$, hence $B_{nl}\ge0$ and is finite. It has even orders there. The two odd branch places of $A_{nl}$ on $z>1$ are therefore unshared, proving geometric independence of the radicands, also after pullback. Counting the two further negative places gives at least 32 branch places on the $m$-line. **Both individual genera are at least 7 and the simultaneous biquadratic curve has genus at least 29**, for every $3\le n<l$ odd. In particular neither type of cross edge is identically free for any distinct pair of generic sections. For arbitrary indices the exact genera follow by the squarefree algorithm above, without assumptions about transversality.

**computational, unformalized** — For example, the computed individual and simultaneous genera on the actual $m$-line are

| $n,l$ | $g_A$ | $g_B$ | $g_{A,B}$ |
|---|---:|---:|---:|
| 3,5 | 31 | 31 | 125 |
| 3,7 | 55 | 55 | 221 |
| 3,9 | 87 | 71 | 317 |
| 5,7 | 71 | 71 | 285 |
| 5,9 | 103 | 103 | 413 |
| 5,15 | 247 | 199 | 893 |

**computational, unformalized** — The script **reflection_surface.py** computes the exact squarefree factors, and **reflection_surface.log** gives all 21 pairs through odd index 15. For $(3,5)$ the abscissae are $8z(4-z)/(z+4)^2$ and $(-24z^6+608z^5-768z^4-9216z^3+18432z^2-8192z)/(z^3+44z^2-80z+64)^2$ respectively. The polynomial representatives and all genera were computed from the group law, not from rounded specializations. In the table the two ordinary branch sets on the $z$-line are disjoint. If they contain $d,e$ distinct roots, the genera are $4d-1$, $4e-1$, $8(d+e)-3$.

### Excluding rational specializations by descent at the 3-division values

**computational, unformalized** — **If exactly one of the two odd indices is divisible by three, the other must be at least 890,501 for a septuple at any rational parameter.** In particular neither residual can be square for $(3,5)$ or $(3,7)$, individually. This result concerns arbitrary height for both the parameter and the divisible index.

Let the two indices be $n=3a+\epsilon$ and $l=3b$, where $\epsilon=\pm1$, $a>0$ is even and $b$ is odd. Write $d_A,d_B$ for the positive squarefree representatives of $4-3z,4+z$. All rational strong parameters give $s\in8\mathbb Z_2$ and $s\in3\mathbb Z_3$. This follows directly from $s=4uv(v^2-u^2)/(u^2+v^2)^2$ for coprime integers $u,v$. Consequently $d_A,d_B\equiv1\bmod24$. Primes dividing the denominator of $s$ occur to even order in both test quantities, and 3 does not divide that denominator.

For an odd prime $p$ with $e=v_p(4+z)>0$ the point $3P$ has formal parameter of valuation $e$, since $U_3=8z(4-z)/(z+4)^2$ has valuation $-2e$. This applies at bad reduction as well, since the point reduces to infinity on an integral Weierstrass model and lies in its formal group. For $p$ odd, multiplying a nonzero formal point by $j$ adds $v_p(j)$ to the parameter valuation. If $p\nmid a$, translation from $\epsilon P$ by $[a](3P)$ gives $v_p(U_n)=e$: the first derivative of the abscissa at $\epsilon P$ is $\pm2s$, a unit. Also $v_p(U_l)=-2(e+v_p(b))$. Thus
$$v_p(B_{nl})=-e-2v_p(b).$$
A square $B_{nl}$ forces $e$ even. Therefore every prime divisor of $d_B$ divides $a$.

Similarly let $e=v_p(4-3z)>0$, so $p\ne2,3$ in the case of interest. The identity $U_3-1=-(3z-4)^2/(z+4)^2$ and translation by $S$ show that $H=3P-S$ has formal parameter of valuation $e$. Since $a$ is even and $b$ odd, $nP=\epsilon P+[a]H$ and $lP=S+[b]H$. For $p\nmid a$ this gives $v_p(U_n)=e$ and $v_p(U_l-1)=2(e+v_p(b))$. In $A_{nl}=1-U_l-U_n(1-U_l/z)$ the last parenthesis is congruent to $1/4$ at $z=4/3$. A square $A_{nl}$ therefore forces $e$ even. Thus every prime factor of $d_A$ divides $a$ as well. The two supports are disjoint because $z\equiv4/3$ and $z\equiv-4$ cannot coincide at an odd prime other than 3, which was already disposed of.

**computational, unformalized** — Each individual square class has to be nontrivial for an ordinary parameter. If $d_B=1$, the three squares $z,1-z,4+z$ give a rational point of $Y^2=X(X+1)(X-4)$ with $X=-z$. PARI reports rank zero and torsion equal to the full 2-torsion, excluding $0<z<1$. If $d_A=1$, use $Y^2=X(X-3)(X-4)$, $X=3z$. Its rank is zero and its torsion has abscissae $0,2,3,4,6$. The only candidate in $0<z<1$ is $z=2/3$, which is not a rational square. In particular if $a$ is a power of two, each individual residual is impossible. If $a$ has at most one odd prime divisor, simultaneous completion is impossible.

**computational, unformalized** — For the numerical bound apply the support test locally. At $p\mid d_A$ the value $4/3$ must be a square $s_p^2$ modulo $p$ and $1\pm s_p$ both squares. At $p\mid d_B$ the analogous conditions hold for $s_p^2=-4$. These tests are necessary from the strong parametrization, and independent of the sign of $s_p$. Testing all squarefree integers $d\equiv1\bmod24$ up through 1000 gives least allowed $d_A=193$ and $d_B=769$. The short finite certificate is **reflection_joint_descent.py** with **reflection_prime_descent.py** (or independently enumerate $d=25,49,\dots,985$ and test each prime divisor as above). Thus $2d_A d_B$ divides $a$ and $a\ge2\cdot193\cdot769$, giving $n\ge890501$. The class pair $(193,769)$ passes the extra modular checks at primes through 97 and the five immediate elliptic-quotient rank filters in the program. It is only a necessary-class candidate.

**computational, unformalized** — For the first two pairs the factorization gives a separate short check of the descent: the cleared squarefree polynomials for $A_{nl},B_{nl}$ respectively have linear factors $3z-4,z+4$. Their resultants with the complementary factors are powers of 2, with absolute values $2^{25}$ for $(3,5)$ and $2^{45}$ for $(3,7)$. The denominators of $z$ are squares. Thus a rational solution of either residual would force the respective forbidden trivial square class above.

### A rational quadratic change with its complete Mordell–Weil group

Set $w^2=m^2-5$, equivalently $m=(t+5/t)/2,\ w=(t-5/t)/2$. The extra section on the normalized cubic is
$$
G=\left(\frac{(m^2-1)(m^2+4)}{(1+m^2)^2},
\frac{w(m^2-1)(m^2-4)}{(1+m^2)^3}\right).
$$
**computational, unformalized** — On the integral model its three abscissa differences are $m^2-5$, $(m^2-1)(m+2)^2$, $(m^2-1)(m-2)^2$. The new cover branches at two good fibres $m=\pm\sqrt5$. The section $G$ meets the nodes at the four $I_2$ fibres over $m=\pm1$ and meets identity components elsewhere. Its height is $8-4/2=6$. The height of $P$ is 4 after pullback. The deck transformation fixes $P$ and negates $G$, giving height pairing zero and rank at least two.

**computational, unformalized** — For the upper bound use the split-cubic specialization criterion of Gusić and Tadić. With $u=t^2+5$, $v=2t$, integral roots are $(u^2+v^2)^2,\ \pm4uv(v^2-u^2)$. For each root the script **reflection_specialize.py** factors its product of differences from the other two, and tests every nonempty subset of the nonconstant irreducible factors at $t=6$, even up to a sign and a factor of 2. None takes a square value. Only 2 divides the numerical contents. Thus specialization is injective. At $t=6$, $m=41/12$, PARI reports rank $[2,2]$.

**computational, unformalized** — There is no extra torsion on this change since $t=1$ specializes to the same torsion order eight as $m=3$. The height determinant of $\langle P,G\rangle$ is 24. Pairings of all rational sections are in $\frac14\mathbb Z$ because the only reducible fibres are of types $I_2,I_4$. Therefore a saturation index $I$ must satisfy $I^2\mid 16\cdot24$. The only possible prime divisor is 2. The Kummer class of $G$ is $(1,m^2-1,m^2-1)$, and $m^2-1$ has the two distinct quadratic factors $t^2\pm2t+5$ modulo squares. Neither $m^2-1$ nor $2(m^2-1)$ is square. The first class $\pm k$ of an order-four point stays nonsquare since the cover is unramified at its simple zeros. Comparing $G,P,P+G$ with the torsion classes given above excludes any halving modulo torsion. Thus the whole group is $\mathbb ZP+\mathbb ZG$ together with $C_2\times C_4$.

**computational, unformalized** — Representatives of the new coset orbits have form $aP+2bG$ with $a>0$ odd, except $(a,b)=(1,0)$. For all $a\le5$, $|b|\le2$, the 49 pairs up to simultaneous conjugation have minimum individual genus 23 and minimum simultaneous genus 101. Both minima occur at $P-2G,P+2G$, with individual genera 27 and 23. **reflection_rational_change.py** computes each pair directly over $\mathbb Q(t)$. For this lowest pair the two residuals also descend to $v=m^2$. Their squarefree polynomials there have degrees 14 and 12, giving quotient genera 6 and 5. The exact genera in this enumeration concern the stated coefficient box.

**computational, unformalized** — There is also a uniform obstruction on this rational change. **If both sections use $G$ with nonzero coefficients, at least one residual has positive genus. For every conjugate pair $aP+2bG,\ aP-2bG$ with $b\ne0$ the $B$ residual alone has genus at least three.** For the first statement use $r=t^2$. Negating $t$ changes the signs of $P,G$, hence every abscissa descends to $\mathbb Q(r)$. Write $v=m^2=(r+5)^2/(4r)$. At $r=-5$, $v=0$ and $G$ specializes on the nodal cubic to $X=-4$ with imaginary ordinate. For $H_b=2bG$ write its limiting abscissa as $h_b$. On the real twist of that nodal curve, $y^2=(1-X)X^2$, the coordinate $T=y/X$ satisfies $X=1-T^2$, and $(T-1)/(T+1)$ is multiplicative. At $G$ one can take $|T|=\sqrt5$. Direct duplication gives $h_1=-4/5$ and the multiplicative parameter gives $-4/5\le h_b<0$ for $|b|\ge1$. Every odd $aP$ has abscissa $O(z)$ and ordinate asymptotic to $\pm s$ at this fibre (it specializes to the node, with abscissa rational in $z$). The chord with $H_b$ gives
$$\frac{X(aP+2bG)}{s}\ \longrightarrow\ \pm\frac{2Y(H_b)}{h_b^2},\qquad
\left|\frac{2Y(H_b)}{h_b^2}\right|=\frac{2\sqrt{1-h_b}}{|h_b|}>1.$$
The limits are purely imaginary. Thus for any two nonzero $G$ coefficients exactly one limiting residual $1\pm uv/z$ is negative. For conjugate coefficients with the same $a$, the negative one is $B$.

**computational, unformalized** — The two adjacent real $r$ values with $v=-1$ are $-7\pm2\sqrt6$. At these parameter values the integral model has smooth fibre $Y^2=X(X^2+64)$ and $P$ specializes to $(0,0)$. The point $G$ specializes on its rational $-6$ twist to $(36,\pm360)$ on $y^2=x^3+2304x$, of infinite order by PARI. All $aP+2bG$ with $b\ne0$ therefore have finite, strictly negative integral-model abscissa there (their ordinates are imaginary). In the normalized model both abscissae go to $-\infty$ at order $(v+1)^{-2}$, whereas $z$ goes to $-\infty$ at order $(v+1)^{-4}$. Consequently $A$ and $B$ are positive near both parameter values. The negative residual at $r=-5$ must change sign on both sides, giving at least two odd branch places on the $r$-line and four on the $t$-line.

**computational, unformalized** — For the conjugate pairs $B$ descends further to $v$. It is positive near $v=-1$, negative at zero, and positive at $v=5$. At $v=5$, $G=S$ and $B=1-U_a^2/z>0$. Indeed $P$ specializes to a nontorsion point, as witnessed by $(0,100/9)$ on the rational twist $y^2=x^3-5x^2-25(80/81)x+125(80/81)$; the bounded component gives $|U_a|\le|s|$, with equality only at 2-torsion. There are two distinct odd branch places inside $(-1,0)$ and $(0,5)$. Both have four unramified preimages on the $t$-line, giving the proposed genus-three lower bound.

### Elliptic changes and a low-degree residual projection

**computational, unformalized** — For $c\in\mathbb Q\setminus\{0,\pm1\}$ put $X(W)=1+ck$. The required quadratic change is $d^2=c(2c+(1+c^2)k)$, with $Y(W)=kd$. As a double cover of the $m$-line it has genus one. At $c=4$ it has rank one, a rational point $m=1/2$, and $W$ has infinite order on that fibre. Its conjugation gives $-W$, so it is an independent section over this genus-one base. At $c=9$ the base also has rank one and an ordinary point $m=3$.

The pair $P+2W,P-2W$ is conjugate. If $X(2W)=1+L$, the two residuals up to squares are
$$L^2+k^2(1-2L),\qquad L^2+6L+k^2.$$
Indeed, with $h=1+L$ the two abscissae have sum $2z(2-h)/h^2$ and product $z(z+4-4h)/h^2$ by the chord formula. Put $a=(c^2-1)^2$, $D=4c(2c+(1+c^2)k)$, so duplication gives $L=ak^2/D$. After removal of square factors the two residual polynomials in $k$ are
$$F_A=D^2-2ak^2D+a^2k^2,\qquad F_B=D^2+6aD+a^2k^2.$$
**computational, unformalized** — They are a cubic and quadratic, respectively. The $k$-line quotient for the two squares together has genus 3. The discriminants and resultant in **reflection_elliptic_change.py** are nonzero at every ordinary rational $c$ (for the monic degree-12 factor use the rational root theorem). Neither polynomial vanishes at $k=\pm1$ or at $D=0$. The degree-four map $m\mapsto k$ branches at $\pm1,\infty$, with even local degrees there. Hence the base radicand and the two residuals have respectively 4, 12 and 8 simple branch points on the $m$-line, mutually disjoint. The genera on the elliptic base with the first, second or both residuals imposed are exactly **13, 9, 41**. For $c=4$ the cubic quotient has rank three. The positive ranks of the separate elliptic curves leave both lifts to be enforced.

**computational, unformalized** — A tempting constant shift would take $X(2W)=2$, so $L=1$ and the first residual becomes $s^2$ identically. However divisibility by two requires $2-s$ and $2+s$ to be squares. Together with $1\pm s$ squares this gives a point $(s^2,s\sqrt{(1-s^2)(4-s^2)})$ on $y^2=x(x-1)(x-4)$. Its rank is zero and its rational group consists exactly of its four points of order dividing two. Thus this free residual produces no ordinary rational specialization. More generally for constant rational $L>0$ which is a square (required by halving), the first residual is $(L-1)^2+(2L-1)s^2$. Its only possibilities to be a square identically on the strong $m$-line have $L=1$ or $1/2$, by testing repeated roots or roots at the branch values of $m\mapsto s$. The latter value is not a rational square. For the second residual the analogous expression $L^2+6L+1-s^2$ has distinct ordinary roots for every $L>0$.

**computational, unformalized** — The integral search for quadratic changes is reproducible separately. Among polynomials $X$ of degree at most four with all five coefficients in $[-5,5]$, extracting the squarefree part of $(X-A)(X-B)(X+B)$ gave 114 distinct nonconstant quadratic extensions of genus at most one. The two genus-zero classes are $m^2-5$ and $1-5m^2$, equivalent under $m\mapsto1/m$ up to a square. For one abscissa per class the full conjugate-pair cover $P\pm2W$ always had degree eight over the $m$-line and genus at least 53. The smallest genus in that integral box is attained, for instance, at $X=-2m^3+2m^2-2m+2$. The lower genus 41 above uses the separate moving family $X/A=1+ck$. The searches are in **reflection_bisections.py** and **reflection_bisection_genera.py**. The polynomial chord search through $P$ with slope numerator coefficients in $[-10,10]$ and denominator at most 4 gave no genus-zero quadratic extension.

**computational, unformalized** — Freezing two rational normalized labels $p,q$ gives a separate small projection. Write $X_1=sp$, $X_2=sq$, and require $1\pm p,1\pm q,1-pq$ squares in advance. The remaining conditions in $s$ are the five linear square classes $1+s,1-s,1-sp,1-sq,1+pq-s(p+q)$. Their generic joint cover has genus 17, and the always-rational points $s=p,q$ give collisions. Taking $q=8p(4-p^2)/(4+p^2)^2$ supplies the initial conditions from $3P$. A check of all 15 degree-three and degree-four elliptic product quotients on 15 such fixed pairs returned positive lower rank bounds on 207 of 225 quotients, with 18 inconclusive and no rank-zero upper bound. This is another presentation of the square-means family from section 6; it supplies no ordinary extension. **reflection_frozen.py** gives the checked rational parameters and individual counts.

**computational, unformalized** — For the first unresolved odd-index pair $(5,7)$, the two squarefree residual numerators on the $z$-line each have degree 18 and are irreducible over $\mathbb Q$. PARI found no proper number subfield in either root field (tested all possible degrees 2, 3, 6 and 9). The bounds for the original surface concern specializations of multiples of $P$. Fibres with new Mordell–Weil generators and isolated rational parameters on the surviving curves remain open.

## Dead ends and remaining scope

- **proved-by-hand** — Including an anchor–antipode pair in the tuple does not force a divisible $2$-torsion point on every induced triple curve. Excluding $3$-torsion on that premise would discard the explicit family in section 3.
- **computational, unformalized** — The paper 75 sextuple's genus-two Jacobian has rank bounds $1$ through $3$. Ordinary rank-one Chabauty remains unjustified, and the bounded point search leaves larger rational points open. The separate 18 DKMS exclusions concern their designated antipodes.
- **computational, unformalized** — The smallest surviving pair of original odd sections by maximum index is $(5,7)$. Its individual curves have genus 71 and the simultaneous cover genus 285. On the rank-two rational change, the smallest simultaneous genus among the 49 tested pairs is 101. Isolated rational parameters and additional generators in special fibres remain open.
- **proved-by-hand** — Recasting the reflection family as four lengths with pairwise square means returns the same existence problem. The orbit calculations supply restrictions on sections of that family. They leave the general four-length problem unresolved.

## Lean statements

The four Lean blocks below were concatenated in document order. The pinned `lean/check.sh` returned `CHECK: OK` for all 45 closed proposition definitions and their supporting definitions. This checks elaboration only. Each proposition still needs a theorem with a checked proof before reuse. Start with `ReflectionCoordinates`, `ReflectionFive`, `ReflectionSeven` and `FromCoset` for fact 9. For the index bound the independent inputs are `DescentSupport`, `DisjointSupports`, `TrivialClassObstruction` and `FiniteMinimum`.

### Rational models and the moving surface

The definitions below are self-contained in the pinned imports. Each capitalized proposition with a type ending in `Prop` names a proof target. A declaration `def Name : Prop := ...` specifies the goal for `theorem name : Name` and supplies no evidence for it. `Pt` represents infinity by `none`; for points on a nonsingular cubic `addE` uses the affine chord, the tangent and the vertical-line cases. The finite-point equalities in `multX` exclude poles. These statements can be proved in the dedicated Lean workspace.

```lean
import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

/-! Rational constructions and reductions proposed as proof targets. -/
namespace TorsionSpec
open DiophantineTuple

def Ordinary (xs : List ℚ) : Prop := xs.Nodup ∧ ∀ x ∈ xs, x ≠ 0
def Tuple (n : ℕ) (xs : List ℚ) : Prop :=
  IsRationalDiophantineTuple xs.toFinset ∧ xs.toFinset.card = n
def Edge (x y : ℚ) : Prop := IsSquare (x*y+1)
abbrev Pt := Option (ℚ × ℚ)
def pt (x y : ℚ) : Pt := some (x,y)
def curve (A B C x : ℚ) : ℚ := x^3+A*x^2+B*x+C
def onE (A B C : ℚ) : Pt → Prop
  | none => True
  | some (x,y) => y^2 = curve A B C x
def addE (A B : ℚ) : Pt → Pt → Pt
  | none, Q => Q
  | P, none => P
  | some (x,y), some (u,v) =>
    if x = u ∧ y + v = 0 then none else
    let j := if x = u then (3*x^2+2*A*x+B)/(2*y) else (v-y)/(u-x)
    let h := j^2-A-x-u
    pt h (j*(x-h)-y)
def mulE (A B : ℚ) (P : Pt) : ℕ → Pt
  | 0 => none
  | n+1 => addE A B (mulE A B P n) P
def coset2 (A B C : ℚ) (P R : Pt) : Prop :=
  ∃ Q : Pt, onE A B C Q ∧ addE A B P (addE A B Q Q) = R
def sm (m : ℚ) : ℚ := 4*m*(1-m^2)/(1+m^2)^2
def km (m : ℚ) : ℚ := (m^4-6*m^2+1)/(1+m^2)^2
def refl (τ x : ℚ) : ℚ := (τ-x)/(1+τ*x)
def entry (s k u : ℚ) : ℚ := (s^2-u)/(s*k)
def mark (s u : ℚ) : Prop :=
  IsSquare (1-u) ∧ IsSquare (1-u/s) ∧ IsSquare (1+u/s)
def ra (z u v : ℚ) : ℚ := 1-u-v+u*v/z
def rb (z u v : ℚ) : ℚ := 1-u*v/z
def base (s k : ℚ) : Prop :=
  s ≠ 0 ∧ k ≠ 0 ∧ s^2+k^2=1 ∧ IsSquare (1+s) ∧ IsSquare (1-s)
def five (s k u : ℚ) : List ℚ :=
  [s/k,(s+1)/k,(s-1)/k,entry s k u,refl (s/k) (entry s k u)]
def seven (s k u v : ℚ) : List ℚ :=
  five s k u ++ [entry s k v,refl (s/k) (entry s k v)]
def multX (s : ℚ) (n : ℕ) (u : ℚ) : Prop :=
  ∃ y : ℚ, mulE (-1) (-s^2) (pt 0 s) n = pt u y

def StrongParam : Prop := ∀ m : ℚ, 1-m^2 ≠ 0 →
  let f := 2*m/(1-m^2)
  sm m = 2*f/(1+f^2) ∧ km m = (1-f^2)/(1+f^2) ∧
  IsSquare (1+f^2) ∧ (sm m)^2+(km m)^2=1 ∧
  IsSquare (1+sm m) ∧ IsSquare (1-sm m)

def StrongParamCovers : Prop := ∀ f : ℚ, IsSquare (1+f^2) ↔
  ∃ m : ℚ, 1-m^2 ≠ 0 ∧ f=2*m/(1-m^2)

def ReflectionCoset : Prop := ∀ s k u y : ℚ, base s k →
  onE (-1) (-s^2) (s^2) (pt u y) →
  (mark s u ↔ coset2 (-1) (-s^2) (s^2) (pt 0 s) (pt u y))

def ReflectionCoordinates : Prop := ∀ s k u v : ℚ, base s k → u ≠ 1 →
  let τ := s/k
  let x := entry s k u
  let w := entry s k v
  (1+τ*x = (1-u)/k^2) ∧
  (1+2*τ*x-x^2 = (1-u^2/s^2)/k^2) ∧
  (1+x*w = ra (s^2) u v/k^2) ∧
  (1+τ*(x+w)-x*w = rb (s^2) u v/k^2) ∧
  (1+τ*x ≠ 0) ∧ (refl τ x = entry s k ((u-s^2)/(u-1)))

def ReflectionTranslation : Prop := ∀ s k u y : ℚ, base s k → u ≠ 1 →
  onE (-1) (-s^2) (s^2) (pt u y) →
  addE (-1) (-s^2) (pt u y) (pt 1 0) =
    pt ((u-s^2)/(u-1)) (-(1-s^2)*y/(u-1)^2)

def ReflectionFive : Prop := ∀ s k u : ℚ, base s k → u ≠ 1 → mark s u →
  Ordinary (five s k u) → Tuple 5 (five s k u)

def ReflectionSeven : Prop := ∀ s k u v : ℚ, base s k → u ≠ 1 → v ≠ 1 →
  mark s u → mark s v → Ordinary (seven s k u v) →
  (Tuple 7 (seven s k u v) ↔ IsSquare (ra (s^2) u v) ∧ IsSquare (rb (s^2) u v))

def ThreeX (z : ℚ) : ℚ := 8*z*(4-z)/(z+4)^2
def FiveX (z : ℚ) : ℚ :=
  (-24*z^6+608*z^5-768*z^4-9216*z^3+18432*z^2-8192*z)/
  (z^3+44*z^2-80*z+64)^2
def SmallMultiples : Prop := ∀ s k : ℚ, base s k →
  let z := s^2
  multX s 3 (ThreeX z) ∧ ThreeX z - 1 = -(3*z-4)^2/(z+4)^2 ∧
  (z^3+44*z^2-80*z+64 ≠ 0 → multX s 5 (FiveX z))

def RationalChange : Prop := ∀ t : ℚ, t ≠ 0 →
  let m := (t+5/t)/2
  let w := (t-5/t)/2
  let s := sm m
  let x := (m^2-1)*(m^2+4)/(1+m^2)^2
  let y := w*(m^2-1)*(m^2-4)/(1+m^2)^3
  w^2=m^2-5 ∧ onE (-1) (-s^2) (s^2) (pt x y) ∧
  (1+m^2)^2*(x-1)=m^2-5 ∧
  (1+m^2)^2*(x-s)=(m^2-1)*(m+2)^2 ∧
  (1+m^2)^2*(x+s)=(m^2-1)*(m-2)^2

def conjugateX (s h y : ℚ) : ℚ := ((y-s)/h)^2+1-h
def ConjugateIdentity : Prop := ∀ s k h y : ℚ, base s k → h ≠ 0 →
  onE (-1) (-s^2) (s^2) (pt h y) →
  let u := conjugateX s h y
  let v := conjugateX s h (-y)
  let L := h-1
  u+v=2*s^2*(2-h)/h^2 ∧ u*v=s^2*(s^2+4-4*h)/h^2 ∧
  h^2*ra (s^2) u v=L^2+k^2*(1-2*L) ∧
  h^2*rb (s^2) u v=L^2+6*L+k^2

def EllipticChange : Prop := ∀ s k c d : ℚ, base s k → c ≠ 0 → c ≠ 1 → c ≠ -1 →
  d ≠ 0 → d^2=c*(2*c+(1+c^2)*k) →
  let D := 4*c*(2*c+(1+c^2)*k)
  let a := (c^2-1)^2
  let L := a*k^2/D
  let W := pt (1+c*k) (k*d)
  D ≠ 0 ∧ onE (-1) (-s^2) (s^2) W ∧
  (∃ y : ℚ, addE (-1) (-s^2) W W = pt (1+L) y) ∧
  (L^2+k^2*(1-2*L)) * D^2 = k^2*(D^2-2*a*k^2*D+a^2*k^2) ∧
  (L^2+6*L+k^2) * D^2 = k^2*(D^2+6*a*D+a^2*k^2)

def FrozenLabels : Prop := ∀ s k p q : ℚ, base s k →
  IsSquare (1+p) → IsSquare (1-p) → IsSquare (1+q) → IsSquare (1-q) →
  IsSquare (1-p*q) → IsSquare (1-s*p) → IsSquare (1-s*q) →
  1-s*p ≠ 0 → 1-s*q ≠ 0 → Ordinary (seven s k (s*p) (s*q)) →
  (Tuple 7 (seven s k (s*p) (s*q)) ↔ IsSquare (1+p*q-s*(p+q)))
```

### Arithmetic exclusions to formalize

`DescentSupport`, `DisjointSupports` and `FiniteMinimum` separate the formal-group, coprimality and finite-residue steps. `RankZeroInputs`, `TrivialClassObstruction`, `FirstPairs` and `IndexExclusion` are **computational, unformalized** as currently justified. `ConstantShift` is also **computational, unformalized**. The natural indices and squarefree representatives below are integers encoded exactly in the rational equations.

```lean
def sfRep (x : ℚ) (d : ℕ) : Prop :=
  0 < d ∧ Squarefree d ∧ ∃ r : ℚ, r ≠ 0 ∧ x = (d : ℚ)*r^2
def splitSupport (A : Bool) (p : ℕ) : Prop := ∃ r u v : ZMod p,
  (if A then 3*r^2=4 else r^2= -4) ∧ u^2=1+r ∧ v^2=1-r
def allowed (A : Bool) (d : ℕ) : Prop :=
  1 < d ∧ Squarefree d ∧ d % 24 = 1 ∧
  ∀ p : ℕ, p.Prime → p ∣ d → 3 < p ∧ splitSupport A p

def DescentSupport : Prop := ∀ (m u v : ℚ) (a b n : ℕ),
  base (sm m) (km m) → 0 < a → Even a → Odd b →
  (n = 3*a+1 ∨ n+1 = 3*a) → multX (sm m) n u → multX (sm m) (3*b) v →
  let z := (sm m)^2
  ((IsSquare (ra z u v) → ∃ d : ℕ, sfRep (4-3*z) d ∧
    d % 24 = 1 ∧ d ∣ a ∧ ∀ p : ℕ, p.Prime → p ∣ d → 3 < p ∧ splitSupport true p) ∧
   (IsSquare (rb z u v) → ∃ d : ℕ, sfRep (4+z) d ∧
    d % 24 = 1 ∧ d ∣ a ∧ ∀ p : ℕ, p.Prime → p ∣ d → 3 < p ∧ splitSupport false p))

def DisjointSupports : Prop := ∀ (m : ℚ) (d e : ℕ),
  base (sm m) (km m) → sfRep (4-3*(sm m)^2) d → sfRep (4+(sm m)^2) e →
  Nat.Coprime d e

def TrivialClassObstruction : Prop := ∀ z : ℚ, 0 < z → z < 1 →
  IsSquare z → IsSquare (1-z) → ¬ IsSquare (4-3*z) ∧ ¬ IsSquare (4+z)

def FiniteMinimum : Prop :=
  (∀ d : ℕ, allowed true d → 193 ≤ d) ∧
  (∀ d : ℕ, allowed false d → 769 ≤ d)

def IndexExclusion : Prop := ∀ (m u v : ℚ) (a b n : ℕ), base (sm m) (km m) →
  0 < a → Even a → Odd b → (n = 3*a+1 ∨ n+1 = 3*a) →
  multX (sm m) n u → multX (sm m) (3*b) v →
  IsSquare (ra ((sm m)^2) u v) → IsSquare (rb ((sm m)^2) u v) → 890501 ≤ n

def FirstPairs : Prop := ∀ (m u v : ℚ) (j : ℕ), base (sm m) (km m) →
  (j = 5 ∨ j = 7) → multX (sm m) 3 u → multX (sm m) j v →
  ¬ IsSquare (ra ((sm m)^2) u v) ∧ ¬ IsSquare (rb ((sm m)^2) u v)

def RankZeroInputs : Prop :=
  (∀ X Y : ℚ, Y^2=X*(X+1)*(X-4) → X=0 ∨ X= -1 ∨ X=4) ∧
  (∀ X Y : ℚ, Y^2=X*(X-3)*(X-4) → X=0 ∨ X=2 ∨ X=3 ∨ X=4 ∨ X=6)

def ConstantShift : Prop := ∀ s : ℚ, s ≠ 0 → s^2 < 1 →
  IsSquare (1-s) → IsSquare (1+s) → IsSquare (2-s) → ¬ IsSquare (2+s)
```

### Marked triples, antipodal labels and the paper 75 construction

`TripleCoset` and `AntipodeMark` include ordinate zero and use the group law on the full cubic. `Paper75` and `Midpoint` give the earlier sextuple and seventh-entry criteria in the physical coordinates. `PublishedWitnesses` is **computational, unformalized** until a tuple proof is checked.

```lean
def a2 (a b c : ℚ) := a*b+a*c+b*c
def a4 (a b c : ℚ) := a*b*c*(a+b+c)
def companion (a c d : ℚ) := (a-1/a-c-d)/(1+c*d)
def label (a t : ℚ) := (a^2-t^2)/(a*(1+t^2))
def nbr (a b c d : ℚ) : Prop := Edge a d ∧ Edge b d ∧ Edge c d

def TripleCoset : Prop := ∀ a b c d y : ℚ, Ordinary [a,b,c] →
  let h := a*b*c
  let A := a2 a b c
  let B := a4 a b c
  onE A B (h^2) (pt (h*d) y) →
  (nbr a b c d ↔ coset2 A B (h^2) (pt 0 h) (pt (h*d) y))

def AntipodeMark : Prop := ∀ a b c : ℚ, Ordinary [a,b,c] →
  let h := a*b*c
  let A := a2 a b c
  let B := a4 a b c
  let T := pt (-b*c) 0
  (coset2 A B (h^2) (pt 0 h) T ↔ IsSquare (1-b/a) ∧ IsSquare (1-c/a)) ∧
  (coset2 A B (h^2) none T ↔ IsSquare (c*(a-b)) ∧ IsSquare (b*(a-c)))

def TripleSeven : Prop := ∀ a b c d e f : ℚ, Ordinary [a,-1/a,b,c,d,e,f] →
  (Tuple 7 [a,-1/a,b,c,d,e,f] ↔
    Edge a b ∧ Edge a c ∧ Edge b c ∧ IsSquare (1-b/a) ∧ IsSquare (1-c/a) ∧
    nbr a b c d ∧ nbr a b c e ∧ nbr a b c f ∧
    IsSquare (1-d/a) ∧ IsSquare (1-e/a) ∧ IsSquare (1-f/a) ∧
    Edge d e ∧ Edge d f ∧ Edge e f)

def ChordEdge : Prop := ∀ A B h j n u v w : ℚ, h ≠ 0 →
  (∀ X : ℚ, curve A B (h^2) X - (j*X+n)^2 = (X-u)*(X-v)*(X-w)) →
  (u*v*w=n^2-h^2) ∧ (w ≠ 0 → u*v+h^2=(n^2+(w-1)*h^2)/w) ∧
  (w=1 → Edge (u/h) (v/h))

def CompanionIdentities : Prop := ∀ a c d : ℚ, a ≠ 0 → 1+c*d ≠ 0 →
  let q := -1/a
  let e := companion a c d
  (1+d*e=(1+a*d)*(1+q*d)/(1+c*d)) ∧
  (1+d*(a+q-d)=(1+a*d)*(1+q*d)) ∧
  (1+c*e ≠ 0 → companion a c e = d)

def LabelIdentities : Prop := ∀ a t u : ℚ, a ≠ 0 → t ≠ 0 → u ≠ 0 →
  let c := label a t
  let d := label a u
  (label a (1/u)=a-1/a-d) ∧
  (1+c*d ≠ 0 → companion a c d = label a (a/(t*u)))

def RegularFamily : Prop := ∀ a s : ℚ, a ≠ 0 → s^2=a^2+2 →
  let b := (a-1/a+s)/2
  let c := (a-1/a-s)/2
  let h := a*b*c
  let A := a2 a b c
  let B := a4 a b c
  let P := pt 0 h
  let S := pt 1 (-1/(4*a))
  Ordinary [a,-1/a,b,c] →
  Tuple 4 [a,-1/a,b,c] ∧ 1+b*c=1/(4*a^2) ∧
  1+a*b=(a+s)^2/4 ∧ 1+a*c=(a-s)^2/4 ∧
  onE A B (h^2) S ∧ mulE A B S 3=none ∧
  mulE A B P 2=pt 1 (1/(4*a)) ∧ mulE A B P 3=pt (-b*c) 0

def FourDivisible : Prop := ∀ r t : ℚ, 0 < r → 0 < t → r ≠ t →
  let A := r^2+t^2
  let B := r^2*t^2
  let R := pt (r*t) (r*t*(r+t))
  onE A B 0 R ∧ mulE A B R 2=pt 0 0 ∧
  (coset2 A B 0 none R ↔ ∃ k : ℚ, r/t=k^2 ∧ IsSquare (1+k^2))

def LabelClass (q x : ℚ) := IsSquare ((1+q^2)*(1+x^2))
def six75 (q p w : ℚ) : List ℚ :=
  let a := w/(p*q)
  [a,-1/a,label a (a*p),label a q,label a (1/(p*q)),label a (1/q)]
def Paper75 : Prop := ∀ q p w : ℚ, q ≠ 0 → p ≠ 0 → w ≠ 0 → q^2 ≠ 1 →
  let a := w/(p*q)
  let z := q^2
  let D := 1+z
  let L := six75 q p w
  let L' := L ++ [label a (q/p)]
  LabelClass q (q*p) → LabelClass q (q/p) → LabelClass q (q*w) →
  LabelClass q (q/w) → IsSquare (D*(w^2+z*p^2)) → Ordinary L →
  Tuple 6 L ∧ (Ordinary L' →
    (Tuple 7 L' ↔ IsSquare (D*(w^2+z^3)) ∧ IsSquare (D*(z+p^2*w^2))))

def Paper75Elliptic : Prop := ∀ q p y₁ y₂ : ℚ, q ≠ 0 →
  let z := q^2
  let D := 1+z
  y₁^2=D*(1+z*p^2) → y₂^2=D*(p^2+z) →
  (p*y₁*y₂/(D*q))^2=p^2*(p^2+z)*(p^2+1/z)

def sqMean (a b : ℚ) := IsSquare ((a^2+b^2)/2)
def midFive (a u : ℚ) : List ℚ :=
  [a,-1/a,(a-1/a)/2,label a u,label a (a/u)]
def Midpoint : Prop := ∀ a u v : ℚ, 0 < a → 0 < u → 0 < v → a ≠ 1 →
  sqMean 1 a → sqMean 1 u → sqMean 1 (a/u) →
  let L := midFive a u
  let L₆ := L ++ [label a v]
  let L₇ := L₆ ++ [label a (a/v)]
  Ordinary L → Tuple 5 L ∧ (Ordinary L₆ →
    (Tuple 6 L₆ ↔ ∀ x ∈ ([1,a,u,a/u] : List ℚ), sqMean v x) ∧
    (Tuple 6 L₆ → Tuple 7 L₇))

def MidpointProjection : Prop := ∀ a u v : ℚ, a ≠ 0 → u ≠ 0 → v ≠ 0 →
  (∀ x ∈ ([1,a,u,a/u] : List ℚ), sqMean v x) →
  let Z := v^2+a^2/v^2
  IsSquare (Z-2*a) ∧ IsSquare (Z+2*a) ∧
  IsSquare (Z+1+a^2) ∧ IsSquare (Z+u^2+(a/u)^2)

def PublishedWitnesses : Prop :=
  Tuple 6 [4820/6713,-6713/4820,-12404587884/9588301885,
    3431235/6471332,283285860/1002165649,-9747036/8089165] ∧
  Tuple 5 [8/15,-15/8,-161/120,18810/38809,-75240/54289] ∧
  Tuple 5 [24/7,-1/7,7,-237336/4139527,161616/37249]
```

### Orbit maps and auxiliary rational curves

The reduction to a norm is one-way in `DKMSNorm` and `FourCycle`. The reverse implication in `TwoVertexConversion` recovers signed roots on the stated chart. Eligibility in the triple coset and distinct nonzero entries must still be checked before claiming a tuple. No genus, rank or search assertion is assumed in these algebraic goals.

```lean
def Fplus (a t : ℚ) :=
  -(4*a^2+4*a*t+1)*(-4*a^4-4*a^3*t-5*a^2+4*t^2-2)/(4*a^2)
def Fminus (a t : ℚ) :=
  (2*a*t-1)*(2*a^2+2*a*t+1)*(2*a*t+2*t^2-1)/(2*a^2)

def TwoVertexConversion : Prop := ∀ a s t : ℚ, a ≠ 0 → s^2=a^2+2 →
  let b := (a-1/a+s)/2
  let c := (a-1/a-s)/2
  let K := a^2*b*c
  let A := a2 a b c
  let h := a*b*c
  let m₀ := a-1/(2*a)
  let s₀ := -1/(4*a)
  let β := 1-K
  let L := t^2-β
  let m := m₀+(2*β*m₀-2*s₀-2*K*t)/L
  let g := K+t*(m-m₀)
  K ≠ 0 → L ≠ 0 →
  g^2=K^2-K*(m^2-A-1)+(s₀-m)^2-h^2 ∧
  (IsSquare (Fplus a t) ∧ IsSquare (Fminus a t) ↔
    ∃ x y : ℚ, x^2+y^2=2-(m^2-A-1)/K ∧ x*y=g/K)

def velu (A B C u : ℚ) :=
  u+2*(3+2*A+B)/(u-1)+4*curve A B C 1/(u-1)^2
def DKMSNorm : Prop := ∀ a b c v u y uPos yPos uNeg yNeg K : ℚ,
  Ordinary [a,b,c] → K ≠ 0 → K ≠ 1 → u ≠ 1 → uPos ≠ 1 → uNeg ≠ 1 →
  -a*b ≠ 1 → -a*c ≠ 1 → -b*c ≠ 1 →
  let A := a2 a b c
  let B := a4 a b c
  let C := (a*b*c)^2
  let S := pt 1 v
  let P := pt u y
  let φ := velu A B C
  let x := φ u
  onE A B C P → onE A B C S → mulE A B S 3 = none →
  addE A B P S = pt uPos yPos → addE A B P (pt 1 (-v)) = pt uNeg yNeg →
  (1-u/K)*(1-uPos/K)*(1-uNeg/K)=(K-1)^2/K^2*((φ K-x)/K) ∧
  (IsSquare (1-u/K) → IsSquare (1-uPos/K) → IsSquare (1-uNeg/K) →
    ∃ z Y : ℚ, x=φ K-K*z^2 ∧ Y^2=(x-φ (-a*b))*(x-φ (-a*c))*(x-φ (-b*c)))

def ComplementaryQuotient : Prop := ∀ K d e f z y : ℚ,
  K ≠ 0 → d ≠ 0 → e ≠ 0 → f ≠ 0 → z ≠ 0 →
  y^2=(d-K*z^2)*(e-K*z^2)*(f-K*z^2) →
  let H := d*e*f
  let V := H/z^2
  (H*y/z^3)^2=(V-K*H/d)*(V-K*H/e)*(V-K*H/f)

def fourNorm (t u : ℚ) :=
  4*u^4+8*t*u^3+(5*t^2-4*t)*u^2-8*t^2*u+4*t^2
def FourCycle : Prop := ∀ a u y uPos yPos uNeg yNeg : ℚ, a ≠ 0 →
  let c := a-1/a
  let t := c^2
  let r := a+1/a
  let P := pt u y
  c ≠ 0 → u ≠ 2 → onE (t-1) (-2*t) t P →
  addE (t-1) (-2*t) P (pt 2 r)=pt uPos yPos →
  addE (t-1) (-2*t) P (pt 2 (-r))=pt uNeg yNeg →
  t^2*(u-2)^2*(1+u*uPos/t)*(1+u*uNeg/t)=fourNorm t u ∧
  (IsSquare (1+u*uPos/t) → IsSquare (1+u*uNeg/t) → IsSquare (fourNorm t u))

def Paper75Norm : Prop := ∀ z x y u v : ℚ, z ≠ 0 → x ≠ u →
  let A := z+1/z
  onE A 1 0 (pt x y) → onE A 1 0 (pt u v) →
  let d := x-u
  let hPos := ((y-v)/d)^2-A-x-u
  let hNeg := ((y+v)/d)^2-A-x-u
  let J := 2*(u*x^2+u^2*x+2*A*u*x+x+u)
  let M := (u*x-1)^2
  d^2*hPos*hNeg=M ∧ d^2*(hPos+hNeg)=J ∧
  d^2*(hPos+z*x)*(hNeg+z*x)=M+z*x*J+z^2*x^2*d^2 ∧
  d^2*(hPos+z^3)*(hNeg+z^3)=M+z^3*J+z^6*d^2 ∧
  d^2*(z+x*hPos)*(z+x*hNeg)=x^2*M+z*x*J+z^2*d^2

def FromCoset : Prop := ∀ s k u y u' y' : ℚ, base s k →
  let A : ℚ := -1
  let B := -s^2
  let C := s^2
  let P := pt 0 s
  onE A B C (pt u y) → onE A B C (pt u' y') →
  coset2 A B C P (pt u y) → coset2 A B C P (pt u' y') →
  u ≠ 1 → u' ≠ 1 → Ordinary (seven s k u u') →
  (Tuple 7 (seven s k u u') ↔ IsSquare (ra C u u') ∧ IsSquare (rb C u u'))

def MarkedEight : Prop := ∀ a b c r s t : ℚ, Ordinary [a,b,c] →
  0 < r → 0 < s → 0 < t → a*b=r^2 → a*c=s^2 → b*c=t^2 →
  let A := a2 a b c
  let B := a4 a b c
  let C := (a*b*c)^2
  ((∃ U : Pt, onE A B C U ∧ mulE A B U 4=pt (-b*c) 0) ↔
    ∃ p v k : ℚ, 0 < p ∧ 0 < v ∧ p^2=s^2-t^2 ∧ v^2=r^2-t^2 ∧
      p/v=k^2 ∧ IsSquare (1+k^2))

def OrderEightFamily : Prop := ∀ a : ℚ, 0 < a → a ≠ 1 → IsSquare (1+a^2) →
  let c := a-1/a
  let t := c^2
  let R := pt 2 (a+1/a)
  onE (t-1) (-2*t) t R ∧ mulE (t-1) (-2*t) R 2 = pt 1 0 ∧
  coset2 (t-1) (-2*t) t none R

def DKMSOrbit : Prop := ∀ a b c v u y j k l n : ℚ, Ordinary [a,b,c] →
  Edge a b → Edge a c → Edge b c →
  let h := a*b*c
  let A := a2 a b c
  let B := a4 a b c
  let S := pt 1 v
  let P := pt u y
  let L := [a,b,c,u/h,j/h,l/h]
  onE A B (h^2) S → mulE A B S 3=none → onE A B (h^2) P →
  coset2 A B (h^2) (pt 0 h) P →
  addE A B P S=pt j k → addE A B P (pt 1 (-v))=pt l n →
  Ordinary L → Tuple 6 L ∧ (Edge (-1/a) b → Edge (-1/a) c →
    Ordinary (L ++ [-1/a]) → (Tuple 7 (L ++ [-1/a]) ↔
    IsSquare (1-u/(a*h)) ∧ IsSquare (1-j/(a*h)) ∧ IsSquare (1-l/(a*h))))

def DirectProduct : Prop := ∀ (L : List ℚ) (x : ℚ),
  (∀ a ∈ L, Edge a x) → IsSquare ((L.map (fun a => 1+a*x)).prod)

def SevenMeans : Prop := ∀ a u v : ℚ, 0 < a → 0 < u → 0 < v →
  let L := midFive a u ++ [label a v,label a (a/v)]
  Ordinary L → ((Tuple 7 L) ↔
    sqMean 1 a ∧ sqMean 1 u ∧ sqMean 1 v ∧ sqMean a u ∧
    sqMean a v ∧ sqMean u v ∧ IsSquare ((a^2+u^2*v^2)/2))

def RankZeroMaps : Prop := ∀ k y : ℚ,
  (y^2=k^4+4 → (k*y)^2=(k^2)^3+4*k^2) ∧
  (y^2=k^4-2*k^2+4 → (k*y)^2=k^2*((k^2)^2-2*k^2+4)) ∧
  (1+k^4=2*y^2 → (4*k*y)^2=(2*k^2)^3+4*(2*k^2))

end TorsionSpec
```


## Sources and reproduction

The elliptic coset, chord identity and order-three construction are in Dujella–Kazalicki–Mikić–Szikszai, *There are infinitely many rational Diophantine sextuples*, arXiv:1507.00569, §2. The known coupled sextuple and specific seventh candidate are rStation paper 75, §6.1–6.2. Its separate five-set companion problem is studied in paper 76. The extension criterion for a regular reciprocal quadruple is paper 153. The fixed-three-anchors genus-one classification and its contact proof are paper 20. Local copies are in the parent `lit/` directory. The fixed-$q$ sum-of-abscissae argument in section 2 concerns a moving antipodal pair. No claim of literature priority is needed for these exclusions.

**computational, unformalized** — The computations use `../venv/bin/python` and PARI 2.19.1. `quotient.py 20` produces the list of specialized ranks. `certify.py` consumes that list in `quotient_search.log` and recomputes the entire rank-zero torsion enumeration. `populated_curve.py`, `four_orbit.py` and `known.py 100000` reproduce the populated examples and the genus or search certificates. `verify.py` also checks the rank-zero auxiliary curves and the midpoint example. All claimed ordinary tuples were checked by numerator and denominator integer square roots.
