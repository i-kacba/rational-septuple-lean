"""Structural analysis of known almost-septuples (Dujella's list, lit/skoro4.txt)."""
import re, sys, itertools
from dt import *

txt = open(sys.argv[1]).read()
sets = re.findall(r"\{([^{}]*)\}", txt)
S7 = []
for s in sets:
    els = [mpq(x.strip()) for x in s.split(",") if x.strip()]
    if len(els) == 7:
        S7.append(els)
print("sets:", len(S7))


def piezas(a, b, c, d):
    return (a * b * c * d - 3) ** 2 == 4 * (a * b + c * d + 3)


def dkms3(a, b, c):
    return (-a**4*b**2*c**2 + 2*a**3*b**3*c**2 + 2*a**3*b**2*c**3 - a**2*b**4*c**2 + 2*a**2*b**3*c**3
            - a**2*b**2*c**4 + 12*a**2*b**2*c**2 + 6*a**2*b*c + 6*a*b**2*c + 6*a*b*c**2 + 4*a*b + 4*a*c + 4*b*c + 3) == 0


stats = {}
for S in S7:
    miss = missing(S)
    labels = "abcdefg"
    idx = {v: labels[i] for i, v in enumerate(S)}
    regq = ["".join(idx[x] for x in q) for q in itertools.combinations(S, 4) if r4(*q) == 0]
    regq5 = []
    for q in itertools.combinations(S, 5):
        if r5(*q) == 0:
            regq5.append("".join(idx[x] for x in q))
    pz = []
    for q in itertools.combinations(S, 4):
        a, b, c, d = q
        for (x, y, z, w) in [(a, b, c, d), (a, c, b, d), (a, d, b, c)]:
            if piezas(x, y, z, w):
                pz.append(idx[x] + idx[y] + "|" + idx[z] + idx[w])
    dk = ["".join(idx[x] for x in t) for t in itertools.combinations(S, 3) if dkms3(*t)]
    m = ["".join(idx[x] for x in p) for p in miss]
    print("miss", m, "regQ", regq, "regQ5", regq5, "piezas", pz, "dkms", dk)
