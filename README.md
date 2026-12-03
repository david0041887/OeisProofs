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

### Checking it yourself

Requires [elan](https://github.com/leanprover/elan) and Git. Versions are pinned in
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

```
lake exe cache get
lake build
```

`lake build` succeeds only if every proof is accepted by the kernel, the `#guard`
comparisons hold, and `OeisProofs/A399155/Axioms.lean` finds no axiom other than
`propext`, `Classical.choice`, `Quot.sound`.

b-file comparison (download `b399155.txt` from the OEIS entry first):

```
lake env lean --run OeisProofs/A399155/CheckBFile.lean path/to/b399155.txt
```
