import Mathlib

namespace A402341

open Polynomial

/-! ## Part 1 : the "t-side" -- two subrings of ℤ[T] -/

/-- `D` : integer polynomials `∑ fᵢ Tⁱ` such that `2ⁱ ∣ i! · fᵢ` for every `i`. -/
def D : Subring ℤ[X] where
  carrier := {F | ∀ i : ℕ, (2 : ℤ) ^ i ∣ (i.factorial : ℤ) * F.coeff i}
  one_mem' := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have hi0 : i ≠ 0 := by omega
      simp [coeff_one, hi0]
  mul_mem' := by
    intro F G hF hG k
    rw [coeff_mul, Finset.mul_sum]
    apply Finset.dvd_sum
    rintro ⟨i, j⟩ hij
    have hij' : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    subst hij'
    simp only
    have h1 := hF i
    have h2 := hG j
    have hfac : ((i + j).factorial : ℤ) = ((i + j).choose j : ℤ) * i.factorial * j.factorial := by
      exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial i j).symm
    rw [hfac, pow_add]
    have hre : ((i + j).choose j : ℤ) * i.factorial * j.factorial * (F.coeff i * G.coeff j)
        = (i + j).choose j * ((i.factorial * F.coeff i) * (j.factorial * G.coeff j)) := by ring
    rw [hre]
    exact Dvd.dvd.mul_left (mul_dvd_mul h1 h2) _
  zero_mem' := by
    intro i
    simp
  add_mem' := by
    intro F G hF hG i
    rw [coeff_add, mul_add]
    exact dvd_add (hF i) (hG i)
  neg_mem' := by
    intro F hF i
    rw [coeff_neg, mul_neg]
    exact (dvd_neg).mpr (hF i)

theorem mem_D {F : ℤ[X]} : F ∈ D ↔ ∀ i : ℕ, (2 : ℤ) ^ i ∣ (i.factorial : ℤ) * F.coeff i :=
  Iff.rfl

theorem C_mem_D (c : ℤ) : C c ∈ D := by
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · have hi0 : i ≠ 0 := by omega
    rw [coeff_C]
    simp only [hi0, ↓reduceIte, mul_zero, dvd_zero]

/-- `2^(2^k)` divides `2 · (2^k)!`. -/
theorem two_pow_dvd (k : ℕ) : 2 ^ (2 ^ k) ∣ 2 * (2 ^ k).factorial := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hnpos : 0 < 2 ^ k := by positivity
    have h2n : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    rw [h2n]
    generalize 2 ^ k = n at *
    have hcb : 2 ∣ Nat.centralBinom n := Nat.two_dvd_centralBinom_of_one_le hnpos
    have hfact : Nat.centralBinom n * n.factorial * n.factorial = (2 * n).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      rwa [show 2 * n - n = n by omega] at this
    have key : 2 * (2 ^ n * 2 ^ n) ∣ 2 * (2 * (2 * n).factorial) := by
      have h4 : 2 * (2 * (2 * n).factorial)
          = Nat.centralBinom n * (2 * n.factorial) * (2 * n.factorial) := by
        rw [← hfact]
        ring
      rw [h4, ← mul_assoc]
      exact mul_dvd_mul (mul_dvd_mul hcb ih) ih
    have := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) key
    rwa [← pow_add, ← two_mul] at this

theorem two_mul_X_pow_mem_D (k : ℕ) : (2 : ℤ[X]) * X ^ (2 ^ k) ∈ D := by
  intro i
  rw [show (2 : ℤ[X]) = C 2 from rfl, coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    have := two_pow_dvd k
    rw [mul_comm] at this
    exact_mod_cast this
  · simp

/-- The polynomials `ẑ_j` : `ẑ_0 = 1 - 2T`, `ẑ_{j+1} = ẑ_j² - 2 T^(2^(j+1))`. -/
noncomputable def zhat : ℕ → ℤ[X]
  | 0 => 1 - 2 * X
  | j + 1 => zhat j ^ 2 - 2 * X ^ (2 ^ (j + 1))

theorem zhat_mem_D : ∀ j, zhat j ∈ D
  | 0 => by
    have h := two_mul_X_pow_mem_D 0
    simp only [pow_zero, pow_one] at h
    exact D.sub_mem D.one_mem h
  | j + 1 => D.sub_mem (D.pow_mem (zhat_mem_D j) 2) (two_mul_X_pow_mem_D (j + 1))

/-- `D'` : polynomials of the form `c + 2 H` with `c` a constant and `H ∈ D`. -/
def D' : Subring ℤ[X] where
  carrier := {F | ∃ c : ℤ, ∃ H ∈ D, F = C c + 2 * H}
  one_mem' := ⟨1, 0, D.zero_mem, by simp⟩
  zero_mem' := ⟨0, 0, D.zero_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨c, H, hH, rfl⟩ ⟨c', H', hH', rfl⟩
    refine ⟨c * c', C c * H' + C c' * H + C 2 * (H * H'), ?_, ?_⟩
    · exact D.add_mem (D.add_mem (D.mul_mem (C_mem_D c) hH') (D.mul_mem (C_mem_D c') hH))
        (D.mul_mem (C_mem_D 2) (D.mul_mem hH hH'))
    · rw [C_mul, show (C (2 : ℤ) : ℤ[X]) = 2 from rfl]
      ring
  add_mem' := by
    rintro _ _ ⟨c, H, hH, rfl⟩ ⟨c', H', hH', rfl⟩
    exact ⟨c + c', H + H', D.add_mem hH hH', by rw [C_add]; ring⟩
  neg_mem' := by
    rintro _ ⟨c, H, hH, rfl⟩
    exact ⟨-c, -H, D.neg_mem hH, by rw [C_neg]; ring⟩

theorem two_mul_mem_D' {H : ℤ[X]} (h : H ∈ D) : 2 * H ∈ D' :=
  ⟨0, H, h, by simp⟩

/-- Coefficients of an element of `D'` : for `i ≥ 1`, `2^(i+1) ∣ i! · fᵢ`. -/
theorem dvd_of_mem_D' {F : ℤ[X]} (h : F ∈ D') {i : ℕ} (hi : 1 ≤ i) :
    (2 : ℤ) ^ (i + 1) ∣ (i.factorial : ℤ) * F.coeff i := by
  obtain ⟨c, H, hH, rfl⟩ := h
  have hi0 : i ≠ 0 := by omega
  rw [coeff_add, coeff_C]
  simp only [hi0, ↓reduceIte, zero_add]
  rw [show (2 : ℤ[X]) = C 2 from rfl, coeff_C_mul, pow_succ]
  have := hH i
  rw [show (i.factorial : ℤ) * (2 * H.coeff i) = (i.factorial * H.coeff i) * 2 by ring]
  exact mul_dvd_mul this (dvd_refl 2)

theorem zhat_sq_mem_D' : ∀ j, zhat j ^ 2 ∈ D'
  | 0 => by
    refine ⟨1, -(2 * X ^ (2 ^ 0)) + 2 * X ^ (2 ^ 1), ?_, ?_⟩
    · exact D.add_mem (D.neg_mem (two_mul_X_pow_mem_D 0)) (two_mul_X_pow_mem_D 1)
    · simp only [zhat, C_1, pow_zero, pow_one]
      ring
  | j + 1 => by
    have ih := zhat_sq_mem_D' j
    have h1 : (2 : ℤ[X]) * X ^ (2 ^ (j + 1)) * zhat j ^ 2 ∈ D :=
      D.mul_mem (two_mul_X_pow_mem_D (j + 1)) (D.pow_mem (zhat_mem_D j) 2)
    have h2 := two_mul_X_pow_mem_D (j + 2)
    have key : zhat (j + 1) ^ 2 = (zhat j ^ 2) ^ 2 - 2 * (2 * X ^ (2 ^ (j + 1)) * zhat j ^ 2)
        + 2 * (2 * X ^ (2 ^ (j + 2))) := by
      have hx : (X : ℤ[X]) ^ (2 ^ (j + 2)) = X ^ (2 ^ (j + 1)) * X ^ (2 ^ (j + 1)) := by
        rw [← pow_add]
        congr 1
        ring
      rw [hx]
      simp only [zhat]
      ring
    rw [key]
    exact D'.add_mem (D'.sub_mem (D'.pow_mem ih 2) (two_mul_mem_D' h1)) (two_mul_mem_D' h2)

theorem zhat_eval_zero : ∀ j, (zhat j).eval 0 = 1
  | 0 => by simp [zhat]
  | j + 1 => by simp [zhat, zhat_eval_zero j]

/-- `Ŝ_r = ẑ_0 ẑ_1 ⋯ ẑ_{r-1}`. -/
noncomputable def Shat (r : ℕ) : ℤ[X] := ∏ j ∈ Finset.range r, zhat j

theorem Shat_pow_mem_D' (r m : ℕ) : Shat r ^ (2 * m) ∈ D' := by
  have h : Shat r ^ (2 * m) = (∏ j ∈ Finset.range r, zhat j ^ 2) ^ m := by
    rw [Shat, pow_mul, Finset.prod_pow]
  rw [h]
  exact D'.pow_mem (D'.prod_mem (fun j _ => zhat_sq_mem_D' j)) m

theorem Shat_pow_coeff_zero (r m : ℕ) : (Shat r ^ (2 * m)).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_pow, Shat, eval_prod]
  simp [zhat_eval_zero]

/-! ## Part 2 : the "x-side" -- power series in `x`, and the substitution `T = x / (1 + x)²` -/

local notation "x" => (PowerSeries.X : PowerSeries ℤ)

theorem isUnit_one_add_x_sq : IsUnit ((1 + x) ^ 2) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp

/-- `w = (1 + x)⁻²` as a power series. -/
noncomputable def w : PowerSeries ℤ := ↑(isUnit_one_add_x_sq.unit⁻¹)

theorem one_add_x_sq_mul_w : (1 + x) ^ 2 * w = 1 := isUnit_one_add_x_sq.mul_val_inv

/-- `t = x / (1 + x)²` as a power series. -/
noncomputable def t : PowerSeries ℤ := x * w

theorem t_mul : t * (1 + x) ^ 2 = x := by
  unfold t
  linear_combination x * one_add_x_sq_mul_w

theorem t_pow_mul (k : ℕ) : t ^ k * ((1 + x) ^ 2) ^ k = x ^ k := by
  rw [← mul_pow, t_mul]

/-- The substitution `T ↦ t`. -/
noncomputable def φ : ℤ[X] →ₐ[ℤ] PowerSeries ℤ := Polynomial.aeval t

theorem φ_X : φ X = t := Polynomial.aeval_X t

/-- `ẑ_j(t) · (1 + x)^(2^(j+1)) = 1 + x^(2^(j+1))`. -/
theorem zhat_spec : ∀ j, φ (zhat j) * (1 + x) ^ (2 ^ (j + 1)) = 1 + x ^ (2 ^ (j + 1))
  | 0 => by
    have h2 : φ 2 = 2 := map_ofNat φ 2
    have h : φ (zhat 0) = 1 - 2 * t := by simp [zhat, φ_X, h2]
    rw [h]
    linear_combination (-2 : PowerSeries ℤ) * t_mul
  | j + 1 => by
    have ih := zhat_spec j
    have h2' : φ 2 = 2 := map_ofNat φ 2
    have h : φ (zhat (j + 1)) = φ (zhat j) ^ 2 - 2 * t ^ (2 ^ (j + 1)) := by
      simp [zhat, φ_X, h2']
    have h1 : (1 + x) ^ (2 ^ (j + 1 + 1)) = ((1 + x) ^ (2 ^ (j + 1))) ^ 2 := by
      rw [← pow_mul, ← pow_succ]
    have h2 : t ^ (2 ^ (j + 1)) * ((1 + x) ^ (2 ^ (j + 1))) ^ 2 = x ^ (2 ^ (j + 1)) := by
      rw [← pow_mul, mul_comm (2 ^ (j + 1)) 2, pow_mul]
      exact t_pow_mul _
    have h3 : x ^ (2 ^ (j + 1 + 1)) = (x ^ (2 ^ (j + 1))) ^ 2 := by
      rw [← pow_mul, ← pow_succ]
    rw [h, h1, h3]
    linear_combination (φ (zhat j) * (1 + x) ^ (2 ^ (j + 1)) + 1 + x ^ (2 ^ (j + 1))) * ih - 2 * h2

/-- `1 + y + y² + ⋯ + y^(2^r - 1) = (1 + y)(1 + y²)(1 + y⁴)⋯(1 + y^(2^(r-1)))`. -/
theorem geom_prod {R : Type*} [CommSemiring R] (y : R) (r : ℕ) :
    ∑ i ∈ Finset.range (2 ^ r), y ^ i = ∏ j ∈ Finset.range r, (1 + y ^ (2 ^ j)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ← ih, pow_succ, mul_two, Finset.sum_range_add]
    simp only [pow_add]
    rw [← Finset.mul_sum]
    ring

theorem sum_two_pow (r : ℕ) : ∑ j ∈ Finset.range r, 2 ^ (j + 1) + 2 = 2 ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (r + 1)]
    linarith

/-- `1 + x + ⋯ + x^(q-1) = Ŝ_r(t) · (1 + x)^(q-1)` with `q = 2^(r+1)`. -/
theorem P_eq (r : ℕ) :
    ∑ i ∈ Finset.range (2 ^ (r + 1)), x ^ i = φ (Shat r) * (1 + x) ^ (2 ^ (r + 1) - 1) := by
  have hK := sum_two_pow r
  have hexp : 2 ^ (r + 1) - 1 = ∑ j ∈ Finset.range r, 2 ^ (j + 1) + 1 := by omega
  calc ∑ i ∈ Finset.range (2 ^ (r + 1)), x ^ i
      = ∏ j ∈ Finset.range (r + 1), (1 + x ^ (2 ^ j)) := geom_prod x (r + 1)
    _ = (∏ j ∈ Finset.range r, (1 + x ^ (2 ^ (j + 1)))) * (1 + x) := by
        rw [Finset.prod_range_succ']
        simp
    _ = (∏ j ∈ Finset.range r, (φ (zhat j) * (1 + x) ^ (2 ^ (j + 1)))) * (1 + x) := by
        congr 1
        exact Finset.prod_congr rfl (fun j _ => (zhat_spec j).symm)
    _ = φ (Shat r) * (1 + x) ^ (2 ^ (r + 1) - 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hexp, pow_succ, Shat, map_prod]
        ring

/-- Coefficient extraction for one monomial. -/
theorem coeff_mono (M i : ℕ) :
    PowerSeries.coeff M ((1 + x) ^ (2 * M) * t ^ i)
      = if i ≤ M then (Nat.centralBinom (M - i) : ℤ) else 0 := by
  split_ifs with h
  · have h1 : (1 + x) ^ (2 * M) * t ^ i = (1 + x) ^ (2 * (M - i)) * x ^ i := by
      have hM : 2 * M = 2 * (M - i) + 2 * i := by omega
      rw [hM, pow_add, pow_mul (1 + x) 2 i, mul_assoc, mul_comm (((1 + x) ^ 2) ^ i), t_pow_mul]
    have h2 : ((1 + x) ^ (2 * (M - i)) : PowerSeries ℤ)
        = (((1 + X) ^ (2 * (M - i)) : ℤ[X]) : PowerSeries ℤ) := by
      simp
    rw [h1, PowerSeries.coeff_mul_X_pow']
    simp only [h, ↓reduceIte]
    rw [h2, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
    rfl
  · have h1 : (1 + x) ^ (2 * M) * t ^ i = x ^ i * ((1 + x) ^ (2 * M) * w ^ i) := by
      unfold t
      ring
    rw [h1, PowerSeries.coeff_X_pow_mul']
    simp only [h, ↓reduceIte]

/-- Coefficient extraction : the coefficient of `x^M` in `(1 + x)^(2M) · E(t)` is
`∑ᵢ eᵢ · C(2(M - i), M - i)`. -/
theorem coeff_extract (E : ℤ[X]) (M : ℕ) :
    PowerSeries.coeff M ((1 + x) ^ (2 * M) * φ E)
      = ∑ i ∈ Finset.range (M + 1), E.coeff i * (Nat.centralBinom (M - i) : ℤ) := by
  induction E using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib, hp, hq]
  | monomial i c =>
    have h1 : φ (monomial i c) = PowerSeries.C c * t ^ i := by
      simp [φ, Polynomial.aeval_monomial]
    rw [h1, mul_left_comm, PowerSeries.coeff_C_mul, coeff_mono]
    by_cases h : i ≤ M
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · rw [Polynomial.coeff_monomial_same]
      · intro k _ hk
        rw [Polynomial.coeff_monomial_of_ne c hk, zero_mul]
      · intro hi
        exact absurd (Finset.mem_range.mpr (by omega)) hi
    · simp only [h, ↓reduceIte, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Polynomial.coeff_monomial_of_ne c (show k ≠ i by omega), zero_mul]

/-! ## Part 3 : arithmetic -/

/-- `J! · C(2J, J) = 2^J · (odd number)`. -/
theorem factorial_mul_centralBinom (J : ℕ) :
    ∃ o : ℕ, Odd o ∧ J.factorial * Nat.centralBinom J = 2 ^ J * o := by
  induction J with
  | zero => exact ⟨1, odd_one, by simp⟩
  | succ J ih =>
    obtain ⟨o, ho, h⟩ := ih
    refine ⟨(2 * J + 1) * o, (odd_two_mul_add_one J).mul ho, ?_⟩
    have hs := Nat.succ_mul_centralBinom_succ J
    calc (J + 1).factorial * Nat.centralBinom (J + 1)
        = J.factorial * ((J + 1) * Nat.centralBinom (J + 1)) := by
          rw [Nat.factorial_succ]
          ring
      _ = J.factorial * (2 * (2 * J + 1) * Nat.centralBinom J) := by rw [hs]
      _ = 2 * (2 * J + 1) * (J.factorial * Nat.centralBinom J) := by ring
      _ = 2 ^ (J + 1) * ((2 * J + 1) * o) := by
          rw [h]
          ring

/-- The arithmetic heart of the proof. -/
theorem key_arith (M : ℕ) (e : ℕ → ℤ) (h0 : e 0 = 1)
    (he : ∀ i, 1 ≤ i → (2 : ℤ) ^ (i + 1) ∣ (i.factorial : ℤ) * e i) :
    ∃ u : ℤ, Odd u ∧
      (M.factorial : ℤ) * ∑ i ∈ Finset.range (M + 1), e i * (Nat.centralBinom (M - i) : ℤ)
        = 2 ^ M * u := by
  have hrest : (2 : ℤ) ^ (M + 1) ∣
      ∑ i ∈ Finset.range M, (M.factorial : ℤ) * (e (i + 1) * (Nat.centralBinom (M - (i + 1)) : ℤ)) := by
    apply Finset.dvd_sum
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨J, rfl⟩ : ∃ J, M = (i + 1) + J := ⟨M - (i + 1), by omega⟩
    rw [Nat.add_sub_cancel_left]
    obtain ⟨c, hc⟩ : ∃ c : ℕ, ((i + 1) + J).factorial = c * (i + 1).factorial * J.factorial :=
      ⟨_, (Nat.add_choose_mul_factorial_mul_factorial (i + 1) J).symm⟩
    obtain ⟨o, -, ho⟩ := factorial_mul_centralBinom J
    have h1 := he (i + 1) (by omega)
    have h2 : (2 : ℤ) ^ J ∣ (J.factorial : ℤ) * (Nat.centralBinom J : ℤ) :=
      ⟨o, by exact_mod_cast ho⟩
    have hre : (((i + 1) + J).factorial : ℤ) * (e (i + 1) * (Nat.centralBinom J : ℤ))
        = c * ((((i + 1).factorial : ℤ) * e (i + 1)) * ((J.factorial : ℤ) * Nat.centralBinom J)) := by
      rw [hc]
      push_cast
      ring
    rw [hre, show i + 1 + J + 1 = (i + 1 + 1) + J by ring, pow_add]
    exact Dvd.dvd.mul_left (mul_dvd_mul h1 h2) _
  obtain ⟨K, hK⟩ := hrest
  obtain ⟨o, ho, hoM⟩ := factorial_mul_centralBinom M
  refine ⟨o + 2 * K, ?_, ?_⟩
  · exact (by exact_mod_cast ho : Odd (o : ℤ)).add_even (even_two_mul K)
  · have hoM' : (M.factorial : ℤ) * (Nat.centralBinom M : ℤ) = 2 ^ M * o := by exact_mod_cast hoM
    rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, hK, h0, Nat.sub_zero, one_mul, hoM', pow_succ]
    ring

/-! ## Part 4 : the sequence and the theorems -/

/-- Central coefficient of `(1 + X + ⋯ + X^(q-1))^n` : the coefficient of `X^⌊(q-1)n/2⌋`. -/
noncomputable def centralCoeff (q n : ℕ) : ℕ :=
  ((∑ i ∈ Finset.range q, (X : ℕ[X]) ^ i) ^ n).coeff ((q - 1) * n / 2)

/-- OEIS A402341 : central coefficient of `(1 + x + x² + ⋯ + x¹⁵)^n`. -/
noncomputable def a (n : ℕ) : ℕ := centralCoeff 16 n

theorem a_def (n : ℕ) :
    a n = ((∑ i ∈ Finset.range 16, (X : ℕ[X]) ^ i) ^ n).coeff (15 * n / 2) := rfl

theorem centralCoeff_cast (r m : ℕ) :
    (centralCoeff (2 ^ (r + 1)) (2 * m) : ℤ)
      = PowerSeries.coeff ((2 ^ (r + 1) - 1) * m)
          ((∑ i ∈ Finset.range (2 ^ (r + 1)), x ^ i) ^ (2 * m)) := by
  have hidx : (2 ^ (r + 1) - 1) * (2 * m) / 2 = (2 ^ (r + 1) - 1) * m := by
    rw [mul_left_comm, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  have hmap : ((∑ i ∈ Finset.range (2 ^ (r + 1)), (X : ℕ[X]) ^ i) ^ (2 * m)).map
        (Nat.castRingHom ℤ)
      = (∑ i ∈ Finset.range (2 ^ (r + 1)), (X : ℤ[X]) ^ i) ^ (2 * m) := by
    simp [Polynomial.map_pow, Polynomial.map_sum]
  have hcoe : (((∑ i ∈ Finset.range (2 ^ (r + 1)), (X : ℤ[X]) ^ i) ^ (2 * m) : ℤ[X]) :
        PowerSeries ℤ)
      = (∑ i ∈ Finset.range (2 ^ (r + 1)), x ^ i) ^ (2 * m) := by
    rw [Polynomial.coe_pow]
    congr 1
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    simp
  unfold centralCoeff
  rw [hidx, ← hcoe, Polynomial.coeff_coe, ← hmap, Polynomial.coeff_map]
  simp

/-- With `M = (q - 1) m` and `c` the central coefficient of `(1 + ⋯ + x^(q-1))^(2m)`,
`q = 2^(r+1)` : `M! · c = 2^M · (odd number)`. -/
theorem main_aux (r m : ℕ) :
    ∃ u : ℤ, Odd u ∧
      (((2 ^ (r + 1) - 1) * m).factorial : ℤ) * (centralCoeff (2 ^ (r + 1)) (2 * m) : ℤ)
        = 2 ^ ((2 ^ (r + 1) - 1) * m) * u := by
  have hexp : (2 ^ (r + 1) - 1) * (2 * m) = 2 * ((2 ^ (r + 1) - 1) * m) := by ring
  have hP : (∑ i ∈ Finset.range (2 ^ (r + 1)), x ^ i) ^ (2 * m)
      = (1 + x) ^ (2 * ((2 ^ (r + 1) - 1) * m)) * φ (Shat r ^ (2 * m)) := by
    rw [P_eq, mul_pow, map_pow, ← pow_mul, hexp, mul_comm]
  rw [centralCoeff_cast, hP, coeff_extract]
  exact key_arith _ _ (Shat_pow_coeff_zero r m)
    (fun i hi => dvd_of_mem_D' (Shat_pow_mem_D' r m) hi)

/-- **Main theorem (general form).**  Let `q = 2^(r+1)`.  For every `m`, the exponent of 2 in
the central coefficient of `(1 + x + ⋯ + x^(q-1))^(2m)` equals the number of ones in the
binary expansion of `(q - 1) m`. -/
theorem multiplicity_centralCoeff (r m : ℕ) :
    multiplicity 2 (centralCoeff (2 ^ (r + 1)) (2 * m))
      = (Nat.digits 2 ((2 ^ (r + 1) - 1) * m)).sum := by
  obtain ⟨u, hu, h⟩ := main_aux r m
  generalize (2 ^ (r + 1) - 1) * m = M at *
  generalize centralCoeff (2 ^ (r + 1)) (2 * m) = c at *
  have hdvd : 2 ^ M ∣ M.factorial * c := by
    have hz : ((2 ^ M : ℕ) : ℤ) ∣ ((M.factorial * c : ℕ) : ℤ) := ⟨u, by push_cast; exact h⟩
    exact Int.natCast_dvd_natCast.mp hz
  have hndvd : ¬ 2 ^ (M + 1) ∣ M.factorial * c := by
    intro hd
    have hz : ((2 ^ (M + 1) : ℕ) : ℤ) ∣ ((M.factorial * c : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hd
    push_cast at hz
    rw [h, pow_succ] at hz
    have h2 : (2 : ℤ) ∣ u := (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ M ≠ 0)).mp hz
    exact (Int.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr h2)
  have hmul : multiplicity 2 (M.factorial * c) = M :=
    multiplicity_eq_of_dvd_of_not_dvd hdvd hndvd
  have hc : c ≠ 0 := by
    rintro rfl
    exact hndvd (by simp)
  have hsplit : multiplicity 2 (M.factorial * c)
      = multiplicity 2 M.factorial + multiplicity 2 c :=
    Nat.multiplicity_mul (Nat.factorial_ne_zero M) hc
  have hleg : (2 - 1) * multiplicity 2 M.factorial = M - (Nat.digits 2 M).sum :=
    Nat.Prime.sub_one_mul_multiplicity_factorial Nat.prime_two
  have hle := Nat.digit_sum_le 2 M
  omega

/-- The same with `padicValNat` (Mathlib's 2-adic valuation on ℕ). -/
theorem padicValNat_centralCoeff (r m : ℕ) :
    padicValNat 2 (centralCoeff (2 ^ (r + 1)) (2 * m))
      = (Nat.digits 2 ((2 ^ (r + 1) - 1) * m)).sum := by
  rw [Nat.padicValNat_def, multiplicity_centralCoeff]

/-- The same in elementary terms : `2^s` divides the central coefficient and `2^(s+1)` does
not, where `s` is the binary digit sum of `(q - 1) m`. -/
theorem dvd_centralCoeff (r m : ℕ) :
    2 ^ (Nat.digits 2 ((2 ^ (r + 1) - 1) * m)).sum ∣ centralCoeff (2 ^ (r + 1)) (2 * m) ∧
    ¬ 2 ^ ((Nat.digits 2 ((2 ^ (r + 1) - 1) * m)).sum + 1) ∣
        centralCoeff (2 ^ (r + 1)) (2 * m) := by
  have hm := multiplicity_centralCoeff r m
  have hne : centralCoeff (2 ^ (r + 1)) (2 * m) ≠ 0 := by
    obtain ⟨u, hu, h⟩ := main_aux r m
    intro h0
    rw [h0] at h
    simp only [Nat.cast_zero, mul_zero] at h
    have hu0 : u = 0 := by
      rcases mul_eq_zero.mp h.symm with h1 | h1
      · exact absurd h1 (by positivity)
      · exact h1
    rw [hu0] at hu
    exact absurd hu (by decide)
  constructor
  · rw [← hm]
    exact pow_multiplicity_dvd 2 _
  · rw [← hm]
    exact pow_succ_multiplicity_not_dvd hne

/-- **Generalization, stated for the number of terms `q = 2^r`, `r ≥ 1`, and even `n`.** -/
theorem general (r n : ℕ) (hr : 1 ≤ r) (hn : Even n) :
    padicValNat 2 (centralCoeff (2 ^ r) n) = (Nat.digits 2 ((2 ^ r - 1) * n / 2)).sum := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨m, rfl⟩ := hn
  have hidx : (2 ^ (r + 1) - 1) * (m + m) / 2 = (2 ^ (r + 1) - 1) * m := by
    rw [← two_mul, mul_left_comm, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rw [hidx, ← two_mul]
  exact padicValNat_centralCoeff r m

/-- **Conjecture of OEIS A402341, proved.**  For even `n`, the 2-adic valuation of `a(n)`
equals the number of ones in the binary expansion of `15 n / 2` (A000120(15n/2)). -/
theorem conjecture (n : ℕ) (hn : Even n) :
    padicValNat 2 (a n) = (Nat.digits 2 (15 * n / 2)).sum :=
  general 4 n (by norm_num) hn

/-- The conjecture in elementary terms. -/
theorem conjecture_dvd (n : ℕ) (hn : Even n) :
    2 ^ (Nat.digits 2 (15 * n / 2)).sum ∣ a n ∧
    ¬ 2 ^ ((Nat.digits 2 (15 * n / 2)).sum + 1) ∣ a n := by
  obtain ⟨m, rfl⟩ := hn
  have h := dvd_centralCoeff 3 m
  have hidx : 15 * (m + m) / 2 = (2 ^ (3 + 1) - 1) * m := by omega
  rw [hidx, ← two_mul]
  exact h

end A402341
