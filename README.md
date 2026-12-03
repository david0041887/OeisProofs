# OeisProofs

Lean 4 / Mathlib formalizations of statements from the OEIS.

Author: Wang Cheng Wei

AI disclosure: the Lean code and this README were written with the assistance of an AI
model (Claude). Every theorem listed below is checked by the Lean kernel; the proofs use
no `sorry`, no additional axioms and no `native_decide`.

License: Apache-2.0 (see `LICENSE`).

## A399155

[OEIS A399155](https://oeis.org/A399155): `a(n) = f(n) - g(n)` for `n >= 2`, where

* `f(n)` is the number of steps to reach 0 by repeatedly subtracting the smallest prime
  factor of the current value,
* `g(n)` is the number of steps to reach 0 by repeatedly subtracting the largest prime
  factor of the current value.

### What is proved

All in `OeisProofs/A399155/Basic.lean` (namespace `A399155`) unless noted.

| Statement in the entry | Lean theorem | Status in the entry (2026-12-03) |
|---|---|---|
| `a(n) >= 0` for all `n >= 2` | `conjecture`, `a_nonneg`, `g_le_f` | conjecture |
| each positive value is attained only finitely often | `finite_level_set`; explicit bound `le_of_a_eq`: `a(n) = k > 0` implies `n <= 24 k` | empirical observation |
| `a(n) = 0` iff `n = 4` or `n` is prime | `a_eq_zero_iff` | stated without proof |
| `a(2p) = p - 2` for odd primes `p` | `a_two_mul_prime` | stated without proof |
| `a(n) = 2` only at `n = 12`, `a(n) = 3` only at `n = 10`, `a(n) = 4` only at `n = 15` (entry: checked for `n <= 20000`) | `a_eq_two_iff`, `a_eq_three_iff`, `a_eq_four_iff` in `DataCheck.lean`, for all `n >= 2`; also `a_eq_one_iff`: `a(n) = 1` iff `n` is 6, 8 or 9 | empirical |

### How the definitions are tied to the entry

1. `IsLeastPrimeFactor`, `IsGreatestPrimeFactor` and the inductive relation
   `ReachesZeroIn` transcribe the wording of the entry directly; the main theorem
   `conjecture` is stated with these only.
2. `f`, `g`, `a` are computable versions. `reaches_iff_f` and `reaches_iff_g` prove that
   they agree with the literal definitions for every `n ≠ 1`; `walks_exist` proves that
   for `n >= 2` both walks reach 0 in a unique number of steps.
3. `DataCheck.lean`: theorem `data_agree` (kernel-checked) says that `a 2, ..., a 91`
   equal the 90 terms of the DATA field; `examples_agree` covers the two worked examples.
4. `CheckBFile.lean` compares `a` with all 9999 terms (`n = 2..10000`) of the b-file
   (a computation by the Lean interpreter, not a kernel proof).

The functions `f`, `g` return the junk value 0 at `n = 0` and `n = 1`; the sequence has
offset 2 and no theorem above uses these values (from 1 no step is possible:
`not_reaches_one`).

### Idea of the proof

Let `s` be the smallest and `p` the largest prime factor of `n >= 2`.

1. `f(n) = 1 + (n - s)/2`: after the first step the value is even, and from an even value
   every step subtracts 2. (`f_even`, `f_formula`; this is the formula of A175126.)
2. Every step of the largest-prime-factor walk subtracts at least 2, so `g(m) <= m/2`.
   (`g_le_half`)
3. Hence `g(n) = 1 + g(n - p) <= 1 + (n - p)/2 <= 1 + (n - s)/2 = f(n)`. (`g_le_f`)
4. For the finiteness statement: `m - p` is still a multiple of `p`, so the primes
   subtracted along the largest-prime-factor walk never decrease, which gives
   `g(n) * p <= n` (`g_mul_maxPrimeFac_le`). From this, for even `n >= 6`,
   `6 (f(n) - g(n)) >= n - 2` (`even_bound`), and for odd composite `n`,
   `6 (f(n) - g(n)) >= n + 6 - 3 s` with `s * s <= n` (`odd_bound`).

## A402341

[OEIS A402341](https://oeis.org/A402341): `a(n)` is the central (largest) coefficient of
`(1 + x + x^2 + ... + x^15)^n`.

Conjecture in the entry (2026-11-17): for even `n`, the 2-adic valuation of `a(n)` equals
`A000120(15 n / 2)`, the number of ones in the binary expansion of `15 n / 2`.

### What is proved

All in `OeisProofs/A402341/Basic.lean` (namespace `A402341`).

| Statement | Lean theorem |
|---|---|
| the conjecture of the entry | `conjecture` (with Mathlib's `padicValNat`), `conjecture_dvd` (as `2^s ∣ a n` and `¬ 2^(s+1) ∣ a n`) |
| generalization: for `q = 2^r`, `r >= 1`, and even `n`, the 2-adic valuation of the central coefficient of `(1 + x + ... + x^(q-1))^n` is the binary digit sum of `(q-1) n / 2` | `general`; also `multiplicity_centralCoeff`, `padicValNat_centralCoeff`, `dvd_centralCoeff` |

For `q = 2` this is the classical fact that `binomial(2m, m)` has 2-adic valuation equal to
the binary digit sum of `m`.

### How the definitions are tied to the entry

1. `centralCoeff q n` is the coefficient of `X^(floor((q-1) n / 2))` in
   `(∑ i < q, X^i)^n`, a Mathlib polynomial; `a n = centralCoeff 16 n`. This is the
   coefficient taken by the PARI program of the entry.
2. `DataCheck.lean`: `aComp` is a computable version (coefficient lists), and `aComp_eq`
   proves `aComp n = a n` for all `n`. Theorem `data_agree` (numbers computed by the
   kernel) says that `a 0, ..., a 19` equal the 20 terms of the DATA field.
3. `CheckBFile.lean` compares `aComp` with all 830 terms (`n = 0..829`) of the b-file and
   checks that in each of these rows the central coefficient is the largest one
   (a computation by the Lean interpreter, not a kernel proof).

Not formalized: the fact that the central coefficient is the largest coefficient for
every `n` (de Bruijn, van Ebbenhorst Tengbergen, Kruyswijk, 1951, cited in the entry).

### Idea of the proof

Let `q = 2^(r+1)`, `n = 2m`, `M = (q-1) m`, and let `s(M)` be the binary digit sum of `M`.

1. `1 + x + ... + x^(q-1) = (1 + x)(1 + x^2)(1 + x^4)...` (`geom_prod`), and
   `1 + x^(2k) = (1 + x^k)^2 - 2 x^k`. With `t = x / (1 + x)^2` (a power series) this gives
   `1 + x + ... + x^(q-1) = S(t) (1 + x)^(q-1)` for an explicit integer polynomial `S`
   (`zhat`, `zhat_spec`, `P_eq`).
2. Hence `a = ∑ e_i binomial(2(M-i), M-i)`, where `e_i` are the coefficients of `S^(2m)`
   and `e_0 = 1` (`coeff_extract`).
3. The integer polynomials `∑ f_i T^i` with `2^i ∣ i! f_i` form a subring `D` containing
   `2 T^(2^k)`; the polynomials `c + 2H` with `H ∈ D` form a subring `D'` containing the
   square of every factor of `S`. Hence `2^(i+1) ∣ i! e_i` for `i >= 1`
   (`D`, `D'`, `zhat_sq_mem_D'`, `dvd_of_mem_D'`).
4. `J! binomial(2J, J) = 2^J · odd` (`factorial_mul_centralBinom`). Therefore
   `M! a = 2^M · odd` (`key_arith`, `main_aux`), and Legendre's formula
   `v_2(M!) = M - s(M)` gives `v_2(a) = s(M)`.

### Checking it yourself

Requires [elan](https://github.com/leanprover/elan) and Git. Versions are pinned in
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

```
lake exe cache get
lake build
```

`lake build` succeeds only if every proof is accepted by the kernel, the `#guard`
comparisons hold, and the `Axioms.lean` files find no axiom other than
`propext`, `Classical.choice`, `Quot.sound`.

b-file comparisons (download the b-files from the OEIS entries first):

```
lake env lean --run OeisProofs/A399155/CheckBFile.lean path/to/b399155.txt
lake env lean --run OeisProofs/A402341/CheckBFile.lean path/to/b402341.txt
```
