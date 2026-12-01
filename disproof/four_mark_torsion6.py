"""Verify the finite rational abscissae for the second-edge Piezas quotient."""
PLANE = 'k*r - k - 4*r^3 - r + 1'
FACTOR_ID = '59882c3d5bd2bf63'


def main():
    from cypari2 import Pari

    pari = Pari()
    pari.default('nbthreads', 1)
    curve = pari.ellinit([0, 13, 0, 48, 64])
    assert pari.ellglobalred(curve)[0] == 14
    assert list(pari.ellrank(curve))[:2] == [0, 0]
    order, structure, generators = pari.elltors(curve)
    assert order == 6 and list(structure) == [6]
    abscissae = {str(pari.ellmul(curve, generators[0], i)[0]) for i in range(1, 6)}
    assert abscissae == {'-8', '-4', '0'}
    print('Conductor 14, rank 0, torsion C6, finite abscissae -8, -4, 0.')


if __name__ == '__main__':
    main()
