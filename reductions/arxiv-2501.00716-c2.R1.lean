import OMAStatements.S_arxiv_2501_00716_c2

-- Reduction arxiv-2501.00716-c2.R1 of the corrected statement arxiv-2501.00716-c2.
-- Credit: @PaulClark4AWC
--
-- Proved here, with no gaps, are 12 of the 14 parts of the statement:
-- * the whole block on the polynomials ξ̂_n (hxi): degree 2n+1, the three named coefficients,
--   the vanishing of the low coefficients, ξ̂_n(0) = ξ̂_n(1) = 0, the coefficient recurrence
--   c_{k+2}(n+1) = k c_k(n) - (k+1) c_{k+1}(n), the recurrence for a_n = c_{n+2}(n) and the
--   harmonic-number closed form a_n = (-1)^(n-1) (n+1)! (H_{n+1} - 1) (induction on n);
--   the ξ̂_n coefficient lemmas follow the merged proof proofs/arxiv-2501.00716.lean;
-- * the initial values A_0 = 1, A_1 = 5, B_0 = 0, B_1 = 6 (direct computation);
-- * from Apéry's recurrence (H1): the Casoratian A_n B_{n+1} - A_{n+1} B_n = 6/(n+1)^3
--   (because (n+2)^3 W_{n+1} = (n+1)^3 W_n), the telescoping formula for B_n / A_n, its strict
--   monotonicity (A_n ≥ 1), the two-dimensional solution space of the recurrence, uniqueness up
--   to scalars when the recurrence also holds at n = 0, and the four differential equations
--   P A = 0, Q α = 0, P B = 6X, Q β = 6X (compared coefficient by coefficient, the n-th
--   coefficient is the recurrence at n - 1, times 1/(n-1)! for the exponential series);
-- * the irrationality criterion `irr`, unconditionally: if r = a/b then every nonzero
--   |r - p/q| is at least 1/(bq), so q^ε < b and only finitely many pairs (p, q) qualify.
-- Left: H1 Apéry's three-term recurrence for A_n and B_n (n ≥ 1), and H2 the denominator
-- theorem d_n^3 B_n ∈ ℤ, the two arithmetic inputs of Apéry's proof.

open Polynomial
open scoped PowerSeries
open OMA.S_arxiv_2501_00716_c2

namespace OMA.R_arxiv_2501_00716_c2_R1

/-- Apéry's recurrence for both sequences, for every `n ≥ 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → aperyRecAt aperyA n ∧ aperyRecAt aperyB n

/-- The denominator theorem: `d_n^3 B_n` is an integer. -/
def H2 : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, (lcmUpTo n : ℚ) ^ 3 * aperyB n = (z : ℚ)

/-! ### The polynomials `hxi` -/

lemma hxi_succ' (n : ℕ) :
    hxi (n + 1) = X ^ 3 * derivative (hxi n) - X ^ 2 * derivative (hxi n) := by
  show X ^ 2 * (X - 1) * derivative (hxi n) = _
  ring

lemma coeff_succ (n j : ℕ) : (hxi (n + 1)).coeff (j + 2) =
    (j : ℤ) * (hxi n).coeff j - ((j : ℤ) + 1) * (hxi n).coeff (j + 1) := by
  rw [hxi_succ', coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']
  rcases j with _ | j
  · simp [coeff_derivative]
  · rw [if_pos (by omega), if_pos (by omega)]
    rw [show j + 1 + 2 - 3 = j by omega, show j + 1 + 2 - 2 = j + 1 by omega,
      coeff_derivative, coeff_derivative]
    push_cast; ring

lemma coeff_succ0 (n : ℕ) : (hxi (n + 1)).coeff 0 = 0 := by
  rw [hxi_succ', coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']; simp

lemma coeff_succ1 (n : ℕ) : (hxi (n + 1)).coeff 1 = 0 := by
  rw [hxi_succ', coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']; simp

lemma hi (n : ℕ) : ∀ j, 2 * n + 1 < j → (hxi n).coeff j = 0 := by
  induction n with
  | zero =>
    intro j hj
    simp [hxi, coeff_X, coeff_one]; omega
  | succ n ih =>
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    rw [coeff_succ, ih i (by omega), ih (i + 1) (by omega)]; ring

lemma lead (n : ℕ) : (hxi n).coeff (2 * n + 1) = ((2 * n - 1).doubleFactorial : ℤ) := by
  induction n with
  | zero => simp [hxi, coeff_X, coeff_one]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, coeff_succ, ih,
      hi n (2 * n + 1 + 1) (by omega), show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
      Nat.doubleFactorial_add_one]
    rcases n with _ | n
    · simp
    · rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; push_cast; ring

lemma hxi1 : hxi 1 = X ^ 3 - X ^ 2 := by
  show X ^ 2 * (X - 1) * derivative (X - 1 : ℤ[X]) = _
  simp; ring

lemma sub2 (n : ℕ) (hn : 1 ≤ n) :
    3 * (hxi n).coeff (2 * n) = -((2 * n + 1).doubleFactorial : ℤ) := by
  induction n, hn using Nat.le_induction with
  | base => rw [hxi1]; simp [coeff_X_pow, Nat.doubleFactorial]
  | succ n hn ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, coeff_succ, lead, show 2 * n + 2 + 1 = (2 * n + 1) + 2 by ring,
      Nat.doubleFactorial_add_two]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, Nat.doubleFactorial_add_two] at ih ⊢
    push_cast at *
    linear_combination (2 * ((m : ℤ) + 1)) * ih

lemma low (n : ℕ) (hn : 1 ≤ n) : (hxi n).coeff (n + 1) = (-1) ^ n * (n.factorial : ℤ) ∧
    (∀ k ≤ n, (hxi n).coeff k = 0) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [hxi1]; refine ⟨by simp [coeff_X_pow], ?_⟩
    intro k hk; interval_cases k <;> simp [coeff_X_pow]
  | succ n hn ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [coeff_succ, h1, h2 n le_rfl, Nat.factorial_succ]; push_cast; ring
    · intro k hk
      rcases k with _ | _ | i
      · exact coeff_succ0 n
      · exact coeff_succ1 n
      · rw [coeff_succ, h2 i (by omega), h2 (i + 1) (by omega)]; ring

lemma next_coeff (m : ℕ) : (hxi (m + 1)).coeff (m + 1 + 2) =
    -(((m + 1 + 1 : ℕ) : ℤ) * (hxi m).coeff (m + 2) + (-1) ^ (m + 1) * ((m + 1).factorial : ℤ)) := by
  rw [coeff_succ]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hxi, coeff_X, coeff_one]
  · rw [(low m hm).1, Nat.factorial_succ]; push_cast; ring

lemma eval_zero_hxi (n : ℕ) (hn : 1 ≤ n) : (hxi n).eval 0 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← coeff_zero_eq_eval_zero]; exact coeff_succ0 m

lemma eval_one_hxi (n : ℕ) (hn : 1 ≤ n) : (hxi n).eval 1 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show (X ^ 2 * (X - 1) * derivative (hxi m)).eval 1 = 0
  simp

lemma harmonic_succ (n : ℕ) : OMA.S_arxiv_2501_00716_c2.harmonic (n + 1) = OMA.S_arxiv_2501_00716_c2.harmonic n + 1 / ((n : ℚ) + 1) := by
  unfold OMA.S_arxiv_2501_00716_c2.harmonic
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast; ring

lemma harmonic_form (n : ℕ) (hn : 1 ≤ n) :
    ((hxi n).coeff (n + 2) : ℚ) =
      (-1 : ℚ) ^ (n - 1) * ((n + 1).factorial : ℚ) *
        (OMA.S_arxiv_2501_00716_c2.harmonic (n + 1) - 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [hxi1]
    rw [harmonic_succ, harmonic_succ]
    simp [coeff_X_pow, OMA.S_arxiv_2501_00716_c2.harmonic]
    norm_num
  | succ n hn ih =>
    have h := next_coeff n
    rw [show n + 1 + 2 = n + 1 + 2 from rfl] at h
    rw [h]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show m + 1 - 1 = m from rfl] at ih
    rw [show m + 1 + 1 - 1 = m + 1 from rfl, harmonic_succ (m + 1 + 1)]
    push_cast
    rw [ih, Nat.factorial_succ (m + 1 + 1)]
    push_cast
    field_simp
    ring

/-! ### Apéry's sequences -/

lemma A_pos (n : ℕ) : 0 < aperyA n := by
  unfold aperyA
  rw [Finset.sum_range_succ']
  have h0 : (aperyCoeff n 0 : ℚ) = 1 := by simp [aperyCoeff]
  rw [h0]
  have : 0 ≤ ∑ k ∈ Finset.range n, (aperyCoeff n (k + 1) : ℚ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  linarith

lemma A0 : aperyA 0 = 1 := by simp [aperyA, aperyCoeff]

lemma A1 : aperyA 1 = 5 := by
  simp [aperyA, aperyCoeff, Finset.sum_range_succ]; norm_num

lemma B0 : aperyB 0 = 0 := by
  simp [aperyB, aperyCoeff, harmonic3, aperyS]

lemma B1 : aperyB 1 = 6 := by
  simp [aperyB, aperyCoeff, harmonic3, aperyS, Finset.sum_range_succ]; norm_num

/-- The recurrence at `n + 1`, written out. -/
lemma rec_succ {u : ℕ → ℚ} {n : ℕ} (h : aperyRecAt u (n + 1)) :
    ((n : ℚ) + 2) ^ 3 * u (n + 2) =
      (34 * ((n : ℚ) + 1) ^ 3 + 51 * ((n : ℚ) + 1) ^ 2 + 27 * ((n : ℚ) + 1) + 5) * u (n + 1) -
        ((n : ℚ) + 1) ^ 3 * u n := by
  unfold aperyRecAt at h
  rw [show n + 1 - 1 = n from rfl] at h
  push_cast at h
  linear_combination h

lemma casoratian (h1 : H1) (n : ℕ) :
    aperyA n * aperyB (n + 1) - aperyA (n + 1) * aperyB n = 6 / ((n : ℚ) + 1) ^ 3 := by
  induction n with
  | zero => rw [A0, A1, B0, B1]; norm_num
  | succ n ih =>
    obtain ⟨ha, hb⟩ := h1 (n + 1) (by omega)
    have ra := rec_succ ha
    have rb := rec_succ hb
    have key : ((n : ℚ) + 2) ^ 3 *
        (aperyA (n + 1) * aperyB (n + 2) - aperyA (n + 2) * aperyB (n + 1)) =
        ((n : ℚ) + 1) ^ 3 * (aperyA n * aperyB (n + 1) - aperyA (n + 1) * aperyB n) := by
      linear_combination aperyA (n + 1) * rb - aperyB (n + 1) * ra
    rw [ih] at key
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hn2 : ((n : ℚ) + 2) ≠ 0 := by positivity
    push_cast
    rw [show (n : ℚ) + 1 + 1 = (n : ℚ) + 2 by ring]
    field_simp
    field_simp at key
    linear_combination key

lemma ratio_step (h1 : H1) (n : ℕ) :
    aperyB (n + 1) / aperyA (n + 1) =
      aperyB n / aperyA n + 6 / (((n : ℚ) + 1) ^ 3 * aperyA n * aperyA (n + 1)) := by
  have c := casoratian h1 n
  have ha := (A_pos n).ne'
  have hb := (A_pos (n + 1)).ne'
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have c' : ((n : ℚ) + 1) ^ 3 * (aperyA n * aperyB (n + 1) - aperyA (n + 1) * aperyB n) = 6 := by
    rw [c]; field_simp
  rw [div_add_div _ _ ha (by positivity), div_eq_div_iff hb (by positivity)]
  linear_combination (aperyA n * aperyA (n + 1)) * c'

lemma ratio (h1 : H1) (n : ℕ) : aperyB n / aperyA n =
    6 * ∑ k ∈ Finset.range n, 1 / (((k : ℚ) + 1) ^ 3 * aperyA k * aperyA (k + 1)) := by
  induction n with
  | zero => simp [B0]
  | succ n ih =>
    rw [ratio_step h1 n, ih, Finset.sum_range_succ]
    ring

lemma ratio_mono (h1 : H1) : StrictMono (fun n => aperyB n / aperyA n) := by
  apply strictMono_nat_of_lt_succ
  intro n
  show aperyB n / aperyA n < aperyB (n + 1) / aperyA (n + 1)
  rw [ratio_step h1 n]
  have : 0 < 6 / (((n : ℚ) + 1) ^ 3 * aperyA n * aperyA (n + 1)) := by
    have := A_pos n; have := A_pos (n + 1); positivity
  linarith

lemma solutions (h1 : H1) (u : ℕ → ℚ) (hu : ∀ n : ℕ, 1 ≤ n → aperyRecAt u n) :
    ∀ n : ℕ, u n = u 0 * aperyA n + ((u 1 - 5 * u 0) / 6) * aperyB n := by
  set c := (u 1 - 5 * u 0) / 6 with hc
  let v : ℕ → ℚ := fun n => u n - (u 0 * aperyA n + c * aperyB n)
  have key : ∀ n, v n = 0 ∧ v (n + 1) = 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp only [v]; rw [A0, B0]; ring
      · simp only [v]; rw [A1, B1, hc]; ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have ru := rec_succ (hu (n + 1) (by omega))
      obtain ⟨ha, hb⟩ := h1 (n + 1) (by omega)
      have ra := rec_succ ha
      have rb := rec_succ hb
      have h0 := ih.1
      have h1' := ih.2
      simp only [v] at h0 h1' ⊢
      have hn2 : ((n : ℚ) + 2) ^ 3 ≠ 0 := by positivity
      have e : ((n : ℚ) + 2) ^ 3 *
          (u (n + 2) - (u 0 * aperyA (n + 2) + c * aperyB (n + 2))) = 0 := by
        linear_combination ru - u 0 * ra - c * rb +
          (34 * ((n : ℚ) + 1) ^ 3 + 51 * ((n : ℚ) + 1) ^ 2 + 27 * ((n : ℚ) + 1) + 5) * h1' -
          ((n : ℚ) + 1) ^ 3 * h0
      rcases mul_eq_zero.mp e with h | h
      · exact absurd h hn2
      · exact h
  intro n
  have := (key n).1
  simp only [v] at this
  linear_combination this

/-! ### The generating functions -/

lemma coeff_eulerD (f : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (eulerD f) = (n : ℚ) * PowerSeries.coeff n f := by
  unfold eulerD
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

lemma coeff_eulerD1 (f : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (eulerD1 f) = ((n : ℚ) + 1) * PowerSeries.coeff n f := by
  unfold eulerD1; rw [map_add, coeff_eulerD]; ring

lemma X2 (h : ℚ⟦X⟧) : PowerSeries.X ^ 2 * h = PowerSeries.X * (PowerSeries.X * h) := by ring

lemma coeff_opP (a : ℕ → ℚ) (m : ℕ) :
    PowerSeries.coeff (m + 2) (opP (PowerSeries.mk a)) =
      ((m : ℚ) + 2) ^ 3 * a (m + 2) -
        (34 * ((m : ℚ) + 1) ^ 3 + 51 * ((m : ℚ) + 1) ^ 2 + 27 * ((m : ℚ) + 1) + 5) * a (m + 1) +
        ((m : ℚ) + 1) ^ 3 * a m := by
  unfold opP
  rw [X2, map_add, map_sub, show m + 2 = (m + 1) + 1 from rfl, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  simp only [map_add, map_sub, map_nsmul]
  simp only [nsmul_eq_mul, coeff_eulerD, coeff_eulerD1, PowerSeries.coeff_mk]
  push_cast; ring

lemma coeff_opP1 (a : ℕ → ℚ) :
    PowerSeries.coeff 1 (opP (PowerSeries.mk a)) = a 1 - 5 * a 0 := by
  unfold opP
  rw [X2, map_add, map_sub, show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
  simp only [map_add, map_sub, map_nsmul]
  simp only [nsmul_eq_mul, coeff_eulerD, coeff_eulerD1, PowerSeries.coeff_mk]
  push_cast; ring

lemma coeff_opP0 (a : ℕ → ℚ) : PowerSeries.coeff 0 (opP (PowerSeries.mk a)) = 0 := by
  unfold opP
  rw [X2, map_add, map_sub, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul]
  simp [coeff_eulerD]

lemma coeff_opQ (a : ℕ → ℚ) (m : ℕ) :
    PowerSeries.coeff (m + 2) (opQ (PowerSeries.mk a)) =
      ((m : ℚ) + 2) ^ 4 * a (m + 2) -
        (34 * ((m : ℚ) + 1) ^ 3 + 51 * ((m : ℚ) + 1) ^ 2 + 27 * ((m : ℚ) + 1) + 5) * a (m + 1) +
        ((m : ℚ) + 1) ^ 2 * a m := by
  unfold opQ
  rw [X2, map_add, map_sub, show m + 2 = (m + 1) + 1 from rfl, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  simp only [map_add, map_sub, map_nsmul]
  simp only [nsmul_eq_mul, coeff_eulerD, coeff_eulerD1, PowerSeries.coeff_mk]
  push_cast; ring

lemma coeff_opQ1 (a : ℕ → ℚ) :
    PowerSeries.coeff 1 (opQ (PowerSeries.mk a)) = a 1 - 5 * a 0 := by
  unfold opQ
  rw [X2, map_add, map_sub, show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
  simp only [map_add, map_sub, map_nsmul]
  simp only [nsmul_eq_mul, coeff_eulerD, coeff_eulerD1, PowerSeries.coeff_mk]
  push_cast; ring

lemma coeff_opQ0 (a : ℕ → ℚ) : PowerSeries.coeff 0 (opQ (PowerSeries.mk a)) = 0 := by
  unfold opQ
  rw [X2, map_add, map_sub, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul]
  simp [coeff_eulerD]

lemma coeff_sixX (n : ℕ) : PowerSeries.coeff n (6 • (PowerSeries.X : ℚ⟦X⟧)) = if n = 1 then 6 else 0 := by
  rw [map_nsmul, PowerSeries.coeff_X]; split_ifs <;> simp


lemma egf_rec {u : ℕ → ℚ} {m : ℕ} (h : aperyRecAt u (m + 1)) :
    ((m : ℚ) + 2) ^ 4 * (u (m + 2) / ((m + 2).factorial : ℚ)) -
      (34 * ((m : ℚ) + 1) ^ 3 + 51 * ((m : ℚ) + 1) ^ 2 + 27 * ((m : ℚ) + 1) + 5) *
        (u (m + 1) / ((m + 1).factorial : ℚ)) +
      ((m : ℚ) + 1) ^ 2 * (u m / (m.factorial : ℚ)) = 0 := by
  have r := rec_succ h
  have hf : (0 : ℚ) < (m.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos m
  rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
  push_cast
  have e : ((m : ℚ) + 2) ^ 4 * (u (m + 2) / (((m : ℚ) + 1 + 1) * (((m : ℚ) + 1) * (m.factorial : ℚ)))) -
      (34 * ((m : ℚ) + 1) ^ 3 + 51 * ((m : ℚ) + 1) ^ 2 + 27 * ((m : ℚ) + 1) + 5) *
        (u (m + 1) / (((m : ℚ) + 1) * (m.factorial : ℚ))) +
      ((m : ℚ) + 1) ^ 2 * (u m / (m.factorial : ℚ)) =
      (((m : ℚ) + 2) ^ 3 * u (m + 2) -
        (34 * ((m : ℚ) + 1) ^ 3 + 51 * ((m : ℚ) + 1) ^ 2 + 27 * ((m : ℚ) + 1) + 5) * u (m + 1) +
        ((m : ℚ) + 1) ^ 3 * u m) / (((m : ℚ) + 1) * (m.factorial : ℚ)) := by
    field_simp
    ring
  rw [e, div_eq_zero_iff]
  left
  linear_combination r

lemma ode (h1 : H1) :
    opP gfA = 0 ∧ opQ egfA = 0 ∧ opP gfB = 6 • PowerSeries.X ∧ opQ egfB = 6 • PowerSeries.X := by
  refine ⟨PowerSeries.ext fun n => ?_, PowerSeries.ext fun n => ?_,
    PowerSeries.ext fun n => ?_, PowerSeries.ext fun n => ?_⟩
  · rw [map_zero]
    rcases n with _ | _ | m
    · exact coeff_opP0 _
    · rw [gfA, coeff_opP1, A0, A1]; norm_num
    · rw [gfA, coeff_opP]; linear_combination (rec_succ (h1 (m + 1) (by omega)).1)
  · rw [map_zero]
    rcases n with _ | _ | m
    · exact coeff_opQ0 _
    · rw [egfA, coeff_opQ1, A0, A1]; norm_num
    · rw [egfA, coeff_opQ]; exact egf_rec (h1 (m + 1) (by omega)).1
  · rw [coeff_sixX]
    rcases n with _ | _ | m
    · rw [gfB, coeff_opP0]; simp
    · rw [gfB, coeff_opP1, B0, B1]; norm_num
    · rw [gfB, coeff_opP, if_neg (by omega)]
      linear_combination (rec_succ (h1 (m + 1) (by omega)).2)
  · rw [coeff_sixX]
    rcases n with _ | _ | m
    · rw [egfB, coeff_opQ0]; simp
    · rw [egfB, coeff_opQ1, B0, B1]; norm_num
    · rw [egfB, coeff_opQ, if_neg (by omega)]; exact egf_rec (h1 (m + 1) (by omega)).2

/-! ### The irrationality criterion -/

lemma irr_crit : ∀ r : ℝ, 0 < r →
    (∃ ε : ℝ, 0 < ε ∧
      {pq : ℕ × ℕ | 0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2 ∧
        0 < |r - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
        |r - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / (pq.2 : ℝ) ^ (1 + ε)}.Infinite) →
    Irrational r := by
  rintro r hr ⟨ε, hε, hinf⟩ ⟨x, hx⟩
  apply hinf
  set d : ℝ := (x.den : ℝ) with hd_def
  have hd : 0 < d := by positivity
  set N : ℕ := ⌈d ^ (1 / ε)⌉₊
  set M : ℕ := ⌈(N : ℝ) * (r + 1)⌉₊
  apply Set.Finite.subset ((Finset.range (M + 1) ×ˢ Finset.range (N + 1)).finite_toSet)
  rintro ⟨p, q⟩ ⟨hp, hq, -, hpos, hlt⟩
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have key : 1 / (d * q) ≤ |r - p / q| := by
    have e : r - p / q = ((x.num * q - p * x.den : ℤ) : ℝ) / (d * q) := by
      rw [← hx, hd_def]
      push_cast
      rw [Rat.cast_def]
      field_simp
    rw [e] at hpos ⊢
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < d * q)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hz : (x.num * q - p * x.den : ℤ) ≠ 0 := by
      intro h; rw [h] at hpos; simp at hpos
    have : (1 : ℤ) ≤ |x.num * q - p * x.den| := Int.one_le_abs hz
    exact_mod_cast this
  have hpow : (1 : ℝ) ≤ (q : ℝ) ^ (1 + ε) := Real.one_le_rpow hq1 (by linarith)
  have hq_bound : (q : ℝ) ^ ε < d := by
    have h1 : 1 / (d * q) < 1 / (q : ℝ) ^ (1 + ε) := lt_of_le_of_lt key hlt
    rw [Real.rpow_add hqR, Real.rpow_one] at h1
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
    have hqe : 0 < (q : ℝ) ^ ε := by positivity
    nlinarith
  have hqN : (q : ℝ) < N := by
    have : (q : ℝ) < d ^ (1 / ε) := by
      calc (q : ℝ) = ((q : ℝ) ^ ε) ^ (1 / ε) := by
            rw [← Real.rpow_mul hqR.le, mul_one_div_cancel hε.ne', Real.rpow_one]
        _ < d ^ (1 / ε) := Real.rpow_lt_rpow (by positivity) hq_bound (by positivity)
    exact lt_of_lt_of_le this (Nat.le_ceil _)
  have hqN' : q < N + 1 := by
    have : q < N := by exact_mod_cast hqN
    omega
  refine ⟨?_, hqN'⟩
  have hlt1 : |r - p / q| < 1 := by
    calc |r - p / q| < 1 / (q : ℝ) ^ (1 + ε) := hlt
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hpow
  have hpq : (p : ℝ) / q < r + 1 := by
    have := (abs_lt.mp hlt1).1; linarith
  have hp' : (p : ℝ) < q * (r + 1) := by
    rwa [div_lt_iff₀ hqR, mul_comm] at hpq
  have hpM : (p : ℝ) < M := by
    calc (p : ℝ) < q * (r + 1) := hp'
      _ ≤ N * (r + 1) := by
          apply mul_le_mul_of_nonneg_right (le_of_lt hqN) (by linarith)
      _ ≤ M := Nat.le_ceil _
  have : p < M := by exact_mod_cast hpM
  omega

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2501_00716_c2.main := by
  intro h1 h2
  refine ⟨?_, ?_, fun n k => coeff_succ n k, harmonic_form, ⟨A0, A1, B0, B1⟩, h1,
    casoratian h1, ratio h1, ratio_mono h1, solutions h1, ?_, h2, ode h1, irr_crit⟩
  · intro n hn
    refine ⟨?_, lead n, sub2 n hn, (low n hn).1, (low n hn).2, ?_⟩
    · apply natDegree_eq_of_le_of_coeff_ne_zero
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro j hj
        exact hi n j (by exact_mod_cast hj)
      · rw [lead]; exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    · intro h2
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [show m + 1 + 2 = (m + 1) + 2 by rfl, coeff_succ, (low m (by omega)).1,
        show m + 1 - 1 = m by omega, Nat.factorial_succ]
      push_cast; ring
  · intro n hn
    exact ⟨eval_zero_hxi n hn, eval_one_hxi n hn⟩
  · intro u hu n
    have h := solutions h1 u (fun k _ => hu k) n
    have h0 := hu 0
    unfold aperyRecAt at h0
    norm_num at h0
    rw [h, show u 1 - 5 * u 0 = 0 by linarith]
    ring

end OMA.R_arxiv_2501_00716_c2_R1

