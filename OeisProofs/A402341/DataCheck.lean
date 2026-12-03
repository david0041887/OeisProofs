/-
A402341 : a computable version of the sequence, proved equal to the literal definition,
and the comparison with the OEIS entry.
-/
import OeisProofs.A402341.Basic

namespace A402341

open Polynomial

/-! ## A computable version -/

/-- Multiply a coefficient list (lowest degree first) by `1 + X^d`. -/
def mulOneAddXPow (d : ℕ) (l : List ℕ) : List ℕ :=
  List.zipWith (· + ·) (l ++ List.replicate d 0) (List.replicate d 0 ++ l)

/-- Multiply a coefficient list by `(1 + X)(1 + X²)(1 + X⁴)(1 + X⁸) = 1 + X + ⋯ + X¹⁵`. -/
def rowNext (l : List ℕ) : List ℕ :=
  mulOneAddXPow 8 (mulOneAddXPow 4 (mulOneAddXPow 2 (mulOneAddXPow 1 l)))

/-- Coefficient list of `(1 + X + ⋯ + X¹⁵)^n`. -/
def row : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => rowNext (row n)

/-- Computable version of `a`. -/
def aComp (n : ℕ) : ℕ := (row n).getD (15 * n / 2) 0

/-- The polynomial with a given coefficient list. -/
noncomputable def toPoly : List ℕ → ℕ[X]
  | [] => 0
  | c :: l => C c + X * toPoly l

theorem toPoly_coeff : ∀ (l : List ℕ) (k : ℕ), (toPoly l).coeff k = l.getD k 0
  | [], k => by simp [toPoly]
  | c :: l, 0 => by simp [toPoly]
  | c :: l, k + 1 => by simp [toPoly, toPoly_coeff l k]

theorem toPoly_replicate_zero (d : ℕ) : toPoly (List.replicate d 0) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [List.replicate_succ, toPoly, ih]

theorem toPoly_append_zeros (l : List ℕ) (d : ℕ) :
    toPoly (l ++ List.replicate d 0) = toPoly l := by
  induction l with
  | nil =>
    rw [List.nil_append, toPoly_replicate_zero]
    rfl
  | cons c l ih => simp [toPoly, ih]

theorem toPoly_zeros_append (d : ℕ) (l : List ℕ) :
    toPoly (List.replicate d 0 ++ l) = X ^ d * toPoly l := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [List.replicate_succ, List.cons_append, toPoly, ih, map_zero, zero_add, pow_succ]
    ring

theorem toPoly_zipWith_add : ∀ (l₁ l₂ : List ℕ), l₁.length = l₂.length →
    toPoly (List.zipWith (· + ·) l₁ l₂) = toPoly l₁ + toPoly l₂
  | [], [], _ => by simp [toPoly]
  | c₁ :: l₁, c₂ :: l₂, h => by
    have h' : l₁.length = l₂.length := by simpa using h
    simp only [List.zipWith_cons_cons, toPoly, toPoly_zipWith_add l₁ l₂ h', map_add]
    ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem toPoly_mulOneAddXPow (d : ℕ) (l : List ℕ) :
    toPoly (mulOneAddXPow d l) = toPoly l * (1 + X ^ d) := by
  unfold mulOneAddXPow
  rw [toPoly_zipWith_add _ _ (by simp [Nat.add_comm]), toPoly_append_zeros, toPoly_zeros_append]
  ring

theorem toPoly_row (n : ℕ) : toPoly (row n) = (∑ i ∈ Finset.range 16, (X : ℕ[X]) ^ i) ^ n := by
  induction n with
  | zero => simp [row, toPoly]
  | succ n ih =>
    have hP : ∑ i ∈ Finset.range 16, (X : ℕ[X]) ^ i
        = (1 + X ^ 1) * (1 + X ^ 2) * (1 + X ^ 4) * (1 + X ^ 8) := by
      rw [show (16 : ℕ) = 2 ^ 4 from rfl, geom_prod]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
    rw [row, rowNext, toPoly_mulOneAddXPow, toPoly_mulOneAddXPow, toPoly_mulOneAddXPow,
      toPoly_mulOneAddXPow, ih, pow_succ, hP]
    ring

/-- The computable version agrees with the literal definition. -/
theorem aComp_eq (n : ℕ) : aComp n = a n := by
  rw [a_def, ← toPoly_row, toPoly_coeff]
  rfl

/-! ## Comparison with the OEIS entry -/

/-- DATA field of https://oeis.org/A402341 (revision 13, fetched 2026-12-03):
20 terms, for n = 0 .. 19. -/
def oeisData : List ℕ :=
  [1,1,16,192,2736,39280,577744,8582336,128912240,1947652092,29632604816,452466790336,6942916764720,106788367505456,1648570691046736,25491847538274240,395320344293410544,6137695417757646851,95516115829966102480,1487718892458984362752]

theorem data_agree_comp : (List.range 20).map aComp = oeisData := by
  decide +kernel

/-- **All 20 DATA terms of the OEIS entry agree with the literal definition `a`**
(the numbers are computed by the Lean kernel). -/
theorem data_agree : (List.range 20).map a = oeisData := by
  rw [← data_agree_comp]
  exact List.map_congr_left (fun n _ => (aComp_eq n).symm)

/-- The two worked examples of the entry: a(2) = 16 and a(3) = 192, where for n = 3 the two
middle coefficients (of x^22 and x^23) are equal. -/
theorem examples_agree : aComp 2 = 16 ∧ aComp 3 = 192 ∧ (row 3).getD 23 0 = 192 := by
  decide +kernel

-- The name says "central (largest)": for n < 40 the central coefficient is the largest one.
#guard (List.range 40).all (fun n => (row n).foldl max 0 == aComp n)

-- Numerical sanity check of the statement itself, for even n < 80.
#guard (List.range 40).all
  (fun m => padicValNat 2 (aComp (2 * m)) == (Nat.digits 2 (15 * (2 * m) / 2)).sum)

end A402341
