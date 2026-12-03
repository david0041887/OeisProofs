/-
OEIS A399155 : a(n) = f(n) - g(n)  (n ≥ 2)

  f(n) = number of steps to reach 0 by repeatedly subtracting the smallest
         prime factor of the current value,
  g(n) = number of steps to reach 0 by repeatedly subtracting the largest
         prime factor of the current value.

This file proves, among other things:

  * `A399155.conjecture`        : for every n ≥ 2, g(n) ≤ f(n)   (the conjecture in the entry)
  * `A399155.a_nonneg`          : the same, written as 0 ≤ a(n)
  * `A399155.a_eq_zero_iff`     : for n ≥ 2, a(n) = 0 ↔ n = 4 or n is prime
  * `A399155.finite_level_set`  : for every k > 0, only finitely many n ≥ 2 have a(n) = k
  * `A399155.le_of_a_eq`        : in fact a(n) = k > 0 forces n ≤ 24 k

The definitions come in two layers:

  1. a literal, relational reading of the text of the entry
     (`IsLeastPrimeFactor`, `IsGreatestPrimeFactor`, `ReachesZeroIn`);
  2. computable functions `f`, `g`, `a`, which are proved to agree with layer 1
     (`reaches_iff_f`, `reaches_iff_g`) and are compared numerically with the
     OEIS data in `A399155/DataCheck.lean`.
-/
import Mathlib

namespace A399155

/-! ## Layer 1 : literal reading of the OEIS text -/

/-- `p` is the smallest prime factor of `m`. -/
def IsLeastPrimeFactor (p m : ℕ) : Prop :=
  p.Prime ∧ p ∣ m ∧ ∀ q : ℕ, q.Prime → q ∣ m → p ≤ q

/-- `p` is the largest prime factor of `m`. -/
def IsGreatestPrimeFactor (p m : ℕ) : Prop :=
  p.Prime ∧ p ∣ m ∧ ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p

/-- `ReachesZeroIn R m k` : starting from `m` and repeatedly subtracting the prime `p`
selected by `R p (current value)`, the value `0` is reached after exactly `k` steps. -/
inductive ReachesZeroIn (R : ℕ → ℕ → Prop) : ℕ → ℕ → Prop
  | done : ReachesZeroIn R 0 0
  | step {m p k : ℕ} : 0 < m → R p m → ReachesZeroIn R (m - p) k → ReachesZeroIn R m (k + 1)

/-! ## Layer 2 : computable definitions -/

/-- Largest prime factor of `n` (junk value `0` when `n = 0` or `n = 1`). -/
def maxPrimeFac (n : ℕ) : ℕ := n.primeFactors.sup id

theorem maxPrimeFac_mem {n : ℕ} (hn : 2 ≤ n) : maxPrimeFac n ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  obtain ⟨p, hp, h⟩ := Finset.exists_mem_eq_sup _ hne id
  unfold maxPrimeFac
  rw [h]
  exact hp

theorem maxPrimeFac_prime {n : ℕ} (hn : 2 ≤ n) : (maxPrimeFac n).Prime :=
  Nat.prime_of_mem_primeFactors (maxPrimeFac_mem hn)

theorem maxPrimeFac_dvd {n : ℕ} (hn : 2 ≤ n) : maxPrimeFac n ∣ n :=
  Nat.dvd_of_mem_primeFactors (maxPrimeFac_mem hn)

theorem le_maxPrimeFac {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (hd : q ∣ n) :
    q ≤ maxPrimeFac n := by
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, by omega⟩
  exact Finset.le_sup (f := id) hmem

theorem maxPrimeFac_le {n : ℕ} (hn : 2 ≤ n) : maxPrimeFac n ≤ n :=
  Nat.le_of_dvd (by omega) (maxPrimeFac_dvd hn)

/-- `f n` : number of steps to reach 0 from `n`, subtracting the smallest prime factor
each time.  (`Nat.minFac n` is Mathlib's smallest prime factor for `n ≥ 2`.) -/
def f (n : ℕ) : ℕ :=
  if h : 2 ≤ n then f (n - n.minFac) + 1 else 0
termination_by n
decreasing_by
  have := Nat.minFac_pos n
  omega

/-- `g n` : number of steps to reach 0 from `n`, subtracting the largest prime factor
each time. -/
def g (n : ℕ) : ℕ :=
  if h : 2 ≤ n then g (n - maxPrimeFac n) + 1 else 0
termination_by n
decreasing_by
  have := (maxPrimeFac_prime h).pos
  omega

/-- The sequence A399155 : `a n = f n - g n` (as an integer). -/
def a (n : ℕ) : ℤ := (f n : ℤ) - (g n : ℤ)

/-! ## Unfolding lemmas -/

theorem f_of_lt_two {n : ℕ} (h : n < 2) : f n = 0 := by
  rw [f]
  simp only [show ¬ 2 ≤ n by omega, dite_false]

theorem f_step {n : ℕ} (h : 2 ≤ n) : f n = f (n - n.minFac) + 1 := by
  conv_lhs => rw [f]
  simp only [h, dite_true]

theorem g_of_lt_two {n : ℕ} (h : n < 2) : g n = 0 := by
  rw [g]
  simp only [show ¬ 2 ≤ n by omega, dite_false]

theorem g_step {n : ℕ} (h : 2 ≤ n) : g n = g (n - maxPrimeFac n) + 1 := by
  conv_lhs => rw [g]
  simp only [h, dite_true]

/-! ## Step 1 : a closed formula for `f` -/

/-- For even `n`, `f n = n / 2`. -/
theorem f_even : ∀ n : ℕ, n % 2 = 0 → f n = n / 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro he
    by_cases h : 2 ≤ n
    · have h2 : n.minFac = 2 := (Nat.minFac_eq_two_iff n).mpr (Nat.dvd_of_mod_eq_zero he)
      rw [f_step h, h2, ih (n - 2) (by omega) (by omega)]
      omega
    · have h0 : n = 0 := by omega
      subst h0
      rw [f_of_lt_two (by omega)]

/-- After the first step the value is even. -/
theorem sub_minFac_even {n : ℕ} (h : 2 ≤ n) : (n - n.minFac) % 2 = 0 := by
  rcases Nat.even_or_odd n with he | ho
  · have h2 : n.minFac = 2 := (Nat.minFac_eq_two_iff n).mpr he.two_dvd
    have := he.two_dvd
    omega
  · have hs : Odd n.minFac := ho.of_dvd_nat (Nat.minFac_dvd n)
    have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
    obtain ⟨c, hc⟩ := ho
    obtain ⟨d, hd⟩ := hs
    omega

/-- For `n ≥ 2`, `f n = (n - s) / 2 + 1` where `s` is the smallest prime factor of `n`.
(This is the formula of OEIS A175126.) -/
theorem f_formula {n : ℕ} (h : 2 ≤ n) : f n = (n - n.minFac) / 2 + 1 := by
  rw [f_step h, f_even _ (sub_minFac_even h)]

/-! ## Step 2 : every step of `g` removes at least 2 -/

theorem g_le_half : ∀ n : ℕ, g n ≤ n / 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : 2 ≤ n
    · have hp := (maxPrimeFac_prime h).two_le
      have hle := maxPrimeFac_le h
      have := ih (n - maxPrimeFac n) (by omega)
      rw [g_step h]
      omega
    · rw [g_of_lt_two (by omega)]
      omega

/-! ## Step 3 : the conjecture -/

/-- `g n ≤ f n` for every natural number `n` (for `n < 2` both sides are `0`). -/
theorem g_le_f (n : ℕ) : g n ≤ f n := by
  by_cases h : 2 ≤ n
  · have hp := maxPrimeFac_prime h
    have hs : n.minFac ≤ maxPrimeFac n := Nat.minFac_le_of_dvd hp.two_le (maxPrimeFac_dvd h)
    have hle := maxPrimeFac_le h
    have := g_le_half (n - maxPrimeFac n)
    rw [g_step h, f_formula h]
    omega
  · rw [g_of_lt_two (by omega), f_of_lt_two (by omega)]

/-- The conjecture of OEIS A399155 : `a(n) ≥ 0` for all `n ≥ 2`. -/
theorem a_nonneg (n : ℕ) (_hn : 2 ≤ n) : 0 ≤ a n := by
  have := g_le_f n
  unfold a
  omega

/-! ## Step 4 : a stronger bound for `g`

Subtracting the largest prime factor `p` of `n` leaves a multiple of `p`, so the primes
subtracted along the way never decrease; hence `g n ≤ n / p`. -/

theorem dvd_sub_self {p m : ℕ} (hd : p ∣ m) : p ∣ m - p := by
  obtain ⟨c, rfl⟩ := hd
  exact ⟨c - 1, by rw [Nat.mul_sub_one]⟩

theorem g_mul_maxPrimeFac_le : ∀ n : ℕ, 2 ≤ n → g n * maxPrimeFac n ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    have hp := maxPrimeFac_prime h
    have hd := maxPrimeFac_dvd h
    have hle := maxPrimeFac_le h
    have hpos := hp.pos
    rw [g_step h]
    by_cases hm : n - maxPrimeFac n = 0
    · rw [hm, g_of_lt_two (by omega)]
      omega
    · have hdm : maxPrimeFac n ∣ n - maxPrimeFac n := dvd_sub_self hd
      have hmp : maxPrimeFac n ≤ n - maxPrimeFac n := Nat.le_of_dvd (by omega) hdm
      have h2 : 2 ≤ n - maxPrimeFac n := by
        have := hp.two_le
        omega
      have hpp : maxPrimeFac n ≤ maxPrimeFac (n - maxPrimeFac n) := le_maxPrimeFac h2 hp hdm
      have ih' := ih (n - maxPrimeFac n) (by omega) h2
      have hmono : g (n - maxPrimeFac n) * maxPrimeFac n
          ≤ g (n - maxPrimeFac n) * maxPrimeFac (n - maxPrimeFac n) :=
        Nat.mul_le_mul_left _ hpp
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem three_mul_g_le {n : ℕ} (h : 2 ≤ n) (h3 : 3 ≤ maxPrimeFac n) : 3 * g n ≤ n := by
  have h1 := g_mul_maxPrimeFac_le n h
  have h2 : g n * 3 ≤ g n * maxPrimeFac n := Nat.mul_le_mul_left _ h3
  omega

/-! ## Step 5 : lower bounds for `f n - g n` -/

/-- If the largest prime factor of `n ≥ 4` is `2`, then `4 ∣ n`. -/
theorem four_dvd_of_maxPrimeFac_eq_two {n : ℕ} (h4 : 4 ≤ n) (hp2 : maxPrimeFac n = 2) :
    4 ∣ n := by
  have h : 2 ≤ n := by omega
  have hd : 2 ∣ n := by
    have := maxPrimeFac_dvd h
    rwa [hp2] at this
  obtain ⟨c, rfl⟩ := hd
  have hq : (Nat.minFac c).Prime := Nat.minFac_prime (by omega)
  have hqd : Nat.minFac c ∣ 2 * c := Dvd.dvd.mul_left (Nat.minFac_dvd c) 2
  have hle := le_maxPrimeFac h hq hqd
  rw [hp2] at hle
  have hq2 : Nat.minFac c = 2 := by
    have := hq.two_le
    omega
  have h2c : 2 ∣ c := (Nat.minFac_eq_two_iff c).mp hq2
  omega

/-- Even `n ≥ 6` : `n ≤ 6 (f n - g n) + 2`. -/
theorem even_bound {n : ℕ} (h6 : 6 ≤ n) (he : n % 2 = 0) : n + 6 * g n ≤ 6 * f n + 2 := by
  have h : 2 ≤ n := by omega
  have hf : f n = n / 2 := f_even n he
  have hp := maxPrimeFac_prime h
  by_cases h3 : 3 ≤ maxPrimeFac n
  · have := three_mul_g_le h h3
    omega
  · have hp2 : maxPrimeFac n = 2 := by
      have := hp.two_le
      omega
    have h4 : 4 ∣ n := four_dvd_of_maxPrimeFac_eq_two (by omega) hp2
    have hm : 2 ≤ n - 2 := by omega
    have hpm := maxPrimeFac_prime hm
    have hm3 : 3 ≤ maxPrimeFac (n - 2) := by
      by_contra hc
      have h22 : maxPrimeFac (n - 2) = 2 := by
        have := hpm.two_le
        omega
      have := four_dvd_of_maxPrimeFac_eq_two (by omega : 4 ≤ n - 2) h22
      omega
    have := three_mul_g_le hm hm3
    have hg : g n = g (n - 2) + 1 := by rw [g_step h, hp2]
    omega

/-- Odd composite `n` : `n + 6 ≤ 6 (f n - g n) + 3 s`, where `s` is the smallest prime
factor of `n`; moreover `s ≥ 3` and `s * s ≤ n`. -/
theorem odd_bound {n : ℕ} (h : 2 ≤ n) (ho : n % 2 = 1) (hnp : ¬ n.Prime) :
    n + 6 + 6 * g n ≤ 6 * f n + 3 * n.minFac ∧ 3 ≤ n.minFac ∧ n.minFac * n.minFac ≤ n := by
  have hsp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hs2 : n.minFac ≠ 2 := by
    intro h2
    have := (Nat.minFac_eq_two_iff n).mp h2
    omega
  have hs3 : 3 ≤ n.minFac := by
    have := hsp.two_le
    omega
  have hp := maxPrimeFac_prime h
  have hsle : n.minFac ≤ maxPrimeFac n := Nat.minFac_le_of_dvd hp.two_le (maxPrimeFac_dvd h)
  have hg := three_mul_g_le h (by omega)
  have hf := f_formula h
  have hev := sub_minFac_even h
  have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  rw [sq] at hsq
  refine ⟨?_, hs3, hsq⟩
  omega

/-! ## Step 6 : where `a n = 0` -/

theorem f_prime {p : ℕ} (hp : p.Prime) : f p = 1 := by
  rw [f_step hp.two_le, hp.minFac_eq, Nat.sub_self, f_of_lt_two (by omega)]

theorem maxPrimeFac_prime_self {p : ℕ} (hp : p.Prime) : maxPrimeFac p = p :=
  (Nat.prime_dvd_prime_iff_eq (maxPrimeFac_prime hp.two_le) hp).mp (maxPrimeFac_dvd hp.two_le)

theorem g_prime {p : ℕ} (hp : p.Prime) : g p = 1 := by
  rw [g_step hp.two_le, maxPrimeFac_prime_self hp, Nat.sub_self, g_of_lt_two (by omega)]

theorem f_four : f 4 = 2 := by
  rw [f_even 4 (by norm_num)]

theorem g_four : g 4 = 2 := by
  have h1 := g_le_half 4
  have h2 : g 4 = g (4 - maxPrimeFac 4) + 1 := g_step (by norm_num)
  have hp := (maxPrimeFac_prime (by norm_num : 2 ≤ 4)).two_le
  have hle := maxPrimeFac_le (by norm_num : 2 ≤ 4)
  have hd := maxPrimeFac_dvd (by norm_num : 2 ≤ 4)
  have h3 : maxPrimeFac 4 = 2 := by
    have hp' := maxPrimeFac_prime (by norm_num : 2 ≤ 4)
    generalize maxPrimeFac 4 = p at *
    interval_cases p
    · rfl
    · omega
    · exact absurd hp' (by norm_num)
  rw [h3] at h2
  have : g (4 - 2) = 1 := g_prime Nat.prime_two
  omega

/-- For `n ≥ 2` : `g n < f n` unless `n = 4` or `n` is prime. -/
theorem g_lt_f {n : ℕ} (h : 2 ≤ n) (h4 : n ≠ 4) (hnp : ¬ n.Prime) : g n < f n := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have h6 : 6 ≤ n := by
      have : n ≠ 2 := fun h2 => hnp (h2 ▸ Nat.prime_two)
      omega
    have := even_bound h6 he
    omega
  · obtain ⟨hb, hs3, hsq⟩ := odd_bound h ho hnp
    have : 3 * n.minFac ≤ n.minFac * n.minFac := Nat.mul_le_mul_right _ hs3
    omega

/-- OEIS comment : for `n ≥ 2`, `a(n) = 0` if and only if `n = 4` or `n` is prime. -/
theorem a_eq_zero_iff {n : ℕ} (h : 2 ≤ n) : a n = 0 ↔ n = 4 ∨ n.Prime := by
  constructor
  · intro ha
    by_contra hcon
    rw [not_or] at hcon
    have := g_lt_f h hcon.1 hcon.2
    unfold a at ha
    omega
  · rintro (rfl | hp)
    · unfold a
      rw [f_four, g_four]
      norm_num
    · unfold a
      rw [f_prime hp, g_prime hp]
      norm_num

/-! ## Step 7 : each positive value is attained only finitely often -/

/-- If `a n = k` with `k > 0` (and `n ≥ 2`), then `n ≤ 24 k`. -/
theorem le_of_a_eq {n k : ℕ} (h : 2 ≤ n) (hk : 0 < k) (ha : a n = (k : ℤ)) : n ≤ 24 * k := by
  unfold a at ha
  have hne4 : n ≠ 4 := by
    rintro rfl
    rw [f_four, g_four] at ha
    omega
  have hnp : ¬ n.Prime := by
    intro hp
    rw [f_prime hp, g_prime hp] at ha
    omega
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have h6 : 6 ≤ n := by
      have : n ≠ 2 := fun h2 => hnp (h2 ▸ Nat.prime_two)
      omega
    have := even_bound h6 he
    omega
  · obtain ⟨hb, hs3, hsq⟩ := odd_bound h ho hnp
    have hs : n.minFac ≤ 6 * k := by
      by_contra hc
      have h4 : 4 * n.minFac ≤ n.minFac * n.minFac := Nat.mul_le_mul_right _ (by omega)
      omega
    omega

/-- OEIS "empirical observation", now a theorem : every positive value is attained by
`a(n)` (`n ≥ 2`) only finitely often. -/
theorem finite_level_set (k : ℤ) (hk : 0 < k) : {n : ℕ | 2 ≤ n ∧ a n = k}.Finite := by
  obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
  have hk' : 0 < k' := by omega
  exact (Set.finite_Iic (24 * k')).subset (fun n hn => le_of_a_eq hn.1 hk' hn.2)

/-! ## Layer 1 and layer 2 agree -/

theorem isLeastPrimeFactor_minFac {n : ℕ} (h : 2 ≤ n) : IsLeastPrimeFactor n.minFac n :=
  ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n,
    fun _ hq hd => Nat.minFac_le_of_dvd hq.two_le hd⟩

theorem isGreatestPrimeFactor_maxPrimeFac {n : ℕ} (h : 2 ≤ n) :
    IsGreatestPrimeFactor (maxPrimeFac n) n :=
  ⟨maxPrimeFac_prime h, maxPrimeFac_dvd h, fun _ hq hd => le_maxPrimeFac h hq hd⟩

theorem IsLeastPrimeFactor.unique {p p' m : ℕ} (h : IsLeastPrimeFactor p m)
    (h' : IsLeastPrimeFactor p' m) : p = p' :=
  le_antisymm (h.2.2 p' h'.1 h'.2.1) (h'.2.2 p h.1 h.2.1)

theorem IsGreatestPrimeFactor.unique {p p' m : ℕ} (h : IsGreatestPrimeFactor p m)
    (h' : IsGreatestPrimeFactor p' m) : p = p' :=
  le_antisymm (h'.2.2 p h.1 h.2.1) (h.2.2 p' h'.1 h'.2.1)

/-- The number of steps is unique as soon as the selected prime is unique. -/
theorem ReachesZeroIn.unique {R : ℕ → ℕ → Prop}
    (hR : ∀ p p' m : ℕ, R p m → R p' m → p = p') {m k k' : ℕ}
    (h : ReachesZeroIn R m k) (h' : ReachesZeroIn R m k') : k = k' := by
  induction h generalizing k' with
  | done =>
    cases h' with
    | done => rfl
    | step hm _ _ => exact absurd hm (lt_irrefl 0)
  | step hm hp _ ih =>
    cases h' with
    | done => exact absurd hm (lt_irrefl 0)
    | step hm' hp' hrest =>
      have hpp := hR _ _ _ hp hp'
      subst hpp
      rw [ih hrest]

/-- Subtracting a prime factor never produces the value `1`. -/
theorem sub_prime_ne_one {p m : ℕ} (hp : p.Prime) (hd : p ∣ m) : m - p ≠ 1 := by
  intro h1
  have h := dvd_sub_self hd
  rw [h1] at h
  exact hp.one_lt.ne' (Nat.dvd_one.mp h)

theorem reaches_f : ∀ n : ℕ, n ≠ 1 → ReachesZeroIn IsLeastPrimeFactor n (f n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h1
    by_cases h : 2 ≤ n
    · have hs := isLeastPrimeFactor_minFac h
      have hpos := hs.1.pos
      rw [f_step h]
      exact ReachesZeroIn.step (by omega) hs
        (ih _ (by omega) (sub_prime_ne_one hs.1 hs.2.1))
    · have h0 : n = 0 := by omega
      subst h0
      rw [f_of_lt_two (by omega)]
      exact ReachesZeroIn.done

theorem reaches_g : ∀ n : ℕ, n ≠ 1 → ReachesZeroIn IsGreatestPrimeFactor n (g n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h1
    by_cases h : 2 ≤ n
    · have hs := isGreatestPrimeFactor_maxPrimeFac h
      have hpos := hs.1.pos
      rw [g_step h]
      exact ReachesZeroIn.step (by omega) hs
        (ih _ (by omega) (sub_prime_ne_one hs.1 hs.2.1))
    · have h0 : n = 0 := by omega
      subst h0
      rw [g_of_lt_two (by omega)]
      exact ReachesZeroIn.done

/-- For `n ≠ 1` : the smallest-prime-factor walk from `n` reaches 0 in exactly `k` steps
iff `k = f n`. -/
theorem reaches_iff_f {n k : ℕ} (hn : n ≠ 1) :
    ReachesZeroIn IsLeastPrimeFactor n k ↔ k = f n := by
  constructor
  · intro h
    exact ReachesZeroIn.unique (fun _ _ _ h1 h2 => h1.unique h2) h (reaches_f n hn)
  · rintro rfl
    exact reaches_f n hn

/-- For `n ≠ 1` : the largest-prime-factor walk from `n` reaches 0 in exactly `k` steps
iff `k = g n`. -/
theorem reaches_iff_g {n k : ℕ} (hn : n ≠ 1) :
    ReachesZeroIn IsGreatestPrimeFactor n k ↔ k = g n := by
  constructor
  · intro h
    exact ReachesZeroIn.unique (fun _ _ _ h1 h2 => h1.unique h2) h (reaches_g n hn)
  · rintro rfl
    exact reaches_g n hn

/-- From `1` neither walk can move (1 has no prime factor), which is why the sequence
starts at `n = 2`. -/
theorem not_reaches_one (R : ℕ → ℕ → Prop) (hR : ∀ p m, R p m → p.Prime ∧ p ∣ m) (k : ℕ) :
    ¬ ReachesZeroIn R 1 k := by
  intro h
  cases h with
  | step _ hp _ =>
    obtain ⟨hpr, hd⟩ := hR _ _ hp
    exact hpr.one_lt.ne' (Nat.dvd_one.mp hd)

/-! ## The conjecture, stated with the literal definitions only -/

/-- **Conjecture of OEIS A399155, proved.**
Let `n ≥ 2`.  If repeatedly subtracting the smallest prime factor of the current value
reaches 0 from `n` in `F` steps, and repeatedly subtracting the largest prime factor
reaches 0 from `n` in `G` steps, then `G ≤ F`. -/
theorem conjecture (n : ℕ) (hn : 2 ≤ n) (F G : ℕ)
    (hF : ReachesZeroIn IsLeastPrimeFactor n F)
    (hG : ReachesZeroIn IsGreatestPrimeFactor n G) : G ≤ F := by
  have h1 : n ≠ 1 := by omega
  rw [(reaches_iff_f h1).mp hF, (reaches_iff_g h1).mp hG]
  exact g_le_f n

/-- For every `n ≥ 2` both walks do reach 0, so `F` and `G` above exist (and are unique). -/
theorem walks_exist (n : ℕ) (hn : 2 ≤ n) :
    (∃! F, ReachesZeroIn IsLeastPrimeFactor n F) ∧
    (∃! G, ReachesZeroIn IsGreatestPrimeFactor n G) := by
  have h1 : n ≠ 1 := by omega
  exact ⟨⟨f n, reaches_f n h1, fun _ h => (reaches_iff_f h1).mp h⟩,
    ⟨g n, reaches_g n h1, fun _ h => (reaches_iff_g h1).mp h⟩⟩

/-! ## A formula stated in the entry, as an extra consistency check -/

/-- OEIS formula : `a(2 p) = p - 2` for odd primes `p`.
(The proof does not use oddness: for `p = 2` it reads `a(4) = 0`, which is also true.) -/
theorem a_two_mul_prime {p : ℕ} (hp : p.Prime) : a (2 * p) = (p : ℤ) - 2 := by
  have hp2 := hp.two_le
  have h : 2 ≤ 2 * p := by omega
  have hf : f (2 * p) = p := by
    rw [f_even _ (by omega)]
    omega
  have hmax : maxPrimeFac (2 * p) = p := by
    apply le_antisymm
    · have hq := maxPrimeFac_prime h
      rcases (Nat.Prime.dvd_mul hq).mp (maxPrimeFac_dvd h) with h2 | hpp
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
        omega
      · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp hpp).le
    · exact le_maxPrimeFac h hp (Dvd.intro_left 2 rfl)
  have hg : g (2 * p) = 2 := by
    rw [g_step h, hmax]
    have : 2 * p - p = p := by omega
    rw [this, g_prime hp]
  unfold a
  rw [hf, hg]
  norm_num

end A399155
