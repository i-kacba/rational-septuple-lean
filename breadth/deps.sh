#!/bin/sh
set -eu
../venv/bin/python -m pip --disable-pip-version-check --no-input --no-cache-dir install --only-binary=:all: --no-deps --target deps passagemath-eclib==10.8.15 passagemath-modules==10.8.15 passagemath-linbox==10.8.15 passagemath-ntl==10.8.15 passagemath-objects==10.8.15 passagemath-categories==10.8.15 passagemath-environment==10.8.15 passagemath-repl==10.8.15 memory_allocator cysignals gmpy2
PYTHONPATH=deps ../venv/bin/python -c 'from sage.libs.eclib.interface import mwrank_EllipticCurve, mwrank_MordellWeil; print(mwrank_MordellWeil.saturate.__doc__)'
