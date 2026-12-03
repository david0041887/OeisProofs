/-
Environment check: a tiny statement that needs Mathlib.
If this file compiles, Lean 4 + Mathlib are installed correctly.
-/
import Mathlib

/-- The product of two consecutive natural numbers is even. -/
theorem envCheck_even_mul_succ (n : ℕ) : Even (n * (n + 1)) :=
  Nat.even_mul_succ_self n

/-- There are infinitely many primes (Euclid), taken from Mathlib. -/
theorem envCheck_infinite_primes (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime :=
  Nat.exists_infinite_primes n
