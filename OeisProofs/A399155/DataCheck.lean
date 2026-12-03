/-
Numerical comparison of the Lean definitions with the OEIS entry A399155.

* `data_agree` is a THEOREM: Lean's kernel itself evaluates `a 2, ..., a 91` and checks
  them against the DATA field (`decide +kernel`, standard axioms only).
* `#guard` evaluates its argument with compiled code and makes the build FAIL if the
  result is not `true` (a computation, not a kernel-checked proof).
-/
import OeisProofs.A399155.Basic

namespace A399155

/-- DATA field of https://oeis.org/A399155 (revision 22, fetched 2026-12-03):
90 terms, for n = 2 .. 91. -/
def oeisData : List ℤ :=
  [0,0,0,0,1,0,1,1,3,0,2,0,5,4,5,0,5,0,6,7,9,0,8,6,11,8,10,0,9,0,9,13,15,11,14,0,17,16,14,0,15,0,18,15,21,0,16,15,17,22,22,0,23,21,20,25,27,0,24,0,29,22,29,26,27,0,30,31,25,0,32,0,35,26,34,29,33,0,28,33,39,0,34,36,41,40,36,0,39,36]

#guard oeisData.length == 90

-- All 90 DATA terms agree with `a`.
#guard (List.range 90).map (fun i => a (i + 2)) == oeisData

-- The two worked examples in the entry.
#guard f 6 == 3 && g 6 == 2 && a 6 == 1
#guard f 10 == 5 && g 10 == 2 && a 10 == 3

-- The closed formula for f (OEIS A175126) on the same range.
#guard (List.range 90).all (fun i => f (i + 2) == (i + 2 - (i + 2).minFac) / 2 + 1)

/-- **All 90 DATA terms of the OEIS entry agree with the Lean definition `a`**
(checked by the kernel). -/
theorem data_agree : (List.range 90).map (fun i => a (i + 2)) = oeisData := by
  decide +kernel

/-- The two worked examples of the entry (checked by the kernel). -/
theorem examples_agree : (f 6 = 3 ∧ g 6 = 2) ∧ (f 10 = 5 ∧ g 10 = 2) := by
  decide +kernel

/-! ## Small values

The entry says: "for n <= 20000 the only solutions are a(n) = 2 at n = 12, a(n) = 3 at
n = 10, and a(n) = 4 at n = 15".  With the bound `le_of_a_eq` (a(n) = k > 0 implies
n ≤ 24 k) a finite kernel computation settles these for ALL n. -/

theorem a_eq_one_iff {n : ℕ} (h : 2 ≤ n) : a n = 1 ↔ n = 6 ∨ n = 8 ∨ n = 9 := by
  constructor
  · intro ha
    have hle : n ≤ 24 * 1 := le_of_a_eq h (by norm_num) (by simpa using ha)
    have key : ∀ m < 25, 2 ≤ m → a m = 1 → m = 6 ∨ m = 8 ∨ m = 9 := by decide +kernel
    exact key n (by omega) h ha
  · rintro (rfl | rfl | rfl) <;> decide +kernel

theorem a_eq_two_iff {n : ℕ} (h : 2 ≤ n) : a n = 2 ↔ n = 12 := by
  constructor
  · intro ha
    have hle : n ≤ 24 * 2 := le_of_a_eq h (by norm_num) (by simpa using ha)
    have key : ∀ m < 49, 2 ≤ m → a m = 2 → m = 12 := by decide +kernel
    exact key n (by omega) h ha
  · rintro rfl
    decide +kernel

theorem a_eq_three_iff {n : ℕ} (h : 2 ≤ n) : a n = 3 ↔ n = 10 := by
  constructor
  · intro ha
    have hle : n ≤ 24 * 3 := le_of_a_eq h (by norm_num) (by simpa using ha)
    have key : ∀ m < 73, 2 ≤ m → a m = 3 → m = 10 := by decide +kernel
    exact key n (by omega) h ha
  · rintro rfl
    decide +kernel

theorem a_eq_four_iff {n : ℕ} (h : 2 ≤ n) : a n = 4 ↔ n = 15 := by
  constructor
  · intro ha
    have hle : n ≤ 24 * 4 := le_of_a_eq h (by norm_num) (by simpa using ha)
    have key : ∀ m < 97, 2 ≤ m → a m = 4 → m = 15 := by decide +kernel
    exact key n (by omega) h ha
  · rintro rfl
    decide +kernel

end A399155
