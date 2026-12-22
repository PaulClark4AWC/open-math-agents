import OMAReductions.R_Erdos264_erdos_264_parts_ii_R2
import Mathlib

/-
Rational prefix-splitting bridge for Erdos Problem 264 (n! as an irrationality sequence).
Discharges hypothesis H3 of Erdos264.erdos_264.parts.ii.R2.
-/

namespace Erdos264R2H3

open Finset

theorem prove_H3 : OMA.R_Erdos264_erdos_264_parts_ii_R2.H3 := by
  intro htail b hb_up hb_lo hsum_ne hb_ne
  obtain ⟨M, hM⟩ := hb_up
  obtain ⟨m, hm⟩ := hb_lo
  set B : ℕ := max 1 (max M.natAbs m.natAbs) with hB_def
  have hB1 : 1 ≤ B := le_max_left _ _
  have hb_abs : ∀ n : ℕ, |b n| ≤ (B : ℤ) := by
    intro n
    have h1 : b n ≤ M := hM ⟨n, rfl⟩
    have h2 : m ≤ b n := hm ⟨n, rfl⟩
    have hM_le : M ≤ (B : ℤ) := by
      have : M ≤ (M.natAbs : ℤ) := Int.le_natAbs
      have : M.natAbs ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    have hm_le : -(B : ℤ) ≤ m := by
      have hneg : -m ≤ ((-m).natAbs : ℤ) := Int.le_natAbs
      rw [Int.natAbs_neg] at hneg
      have : -(m.natAbs : ℤ) ≤ m := by omega
      have : m.natAbs ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    rw [abs_le]
    omega
  have hb_nz : ∀ n : ℕ, b n ≠ 0 := by
    intro n h0
    exact hb_ne ⟨n, h0⟩
  set N0 : ℕ := 2 * B + 2 with hN0_def
  have hN0_ge : 2 * B + 2 ≤ N0.factorial := Nat.self_le_factorial N0
  have hBN0 : B < N0.factorial := by omega
  let f : ℕ → ℝ := fun n => (1 : ℝ) / (((n.factorial : ℤ) + b n : ℤ) : ℝ)
  have htail_sum : Summable (fun n : ℕ => f (n + N0)) := by
    have hdom : Summable (fun n : ℕ => (2 : ℝ) / ((n + N0).factorial : ℝ)) := by
      have h1 : Summable (fun k : ℕ => (1 : ℝ) ^ k / (k.factorial : ℝ)) :=
        Real.summable_pow_div_factorial 1
      have h2 : Summable (fun k : ℕ => (2 : ℝ) / (k.factorial : ℝ)) := by
        simpa [div_eq_mul_inv] using h1.mul_left (2 : ℝ)
      exact (summable_nat_add_iff N0).mpr h2
    refine Summable.of_norm_bounded hdom (fun n => ?_)
    have hfact_ge : 2 * B + 2 ≤ (n + N0).factorial :=
      le_trans hN0_ge (Nat.factorial_le (Nat.le_add_left N0 n))
    have hbn : |b (n + N0)| ≤ (B : ℤ) := hb_abs (n + N0)
    have hden_ge : (((n + N0).factorial : ℤ) : ℝ) ≤ 2 * (((n + N0).factorial : ℤ) + b (n + N0) : ℤ) := by
      have hZ : ((n + N0).factorial : ℤ) ≤ 2 * (((n + N0).factorial : ℤ) + b (n + N0)) := by
        have := (abs_le.mp hbn).1
        omega
      exact_mod_cast hZ
    have hden_pos : (0 : ℝ) < ((((n + N0).factorial : ℤ) + b (n + N0) : ℤ) : ℝ) := by
      have hfact_pos : (0 : ℝ) < (((n + N0).factorial : ℤ) : ℝ) := by
        exact_mod_cast Nat.factorial_pos (n + N0)
      linarith
    have hfact_pos : (0 : ℝ) < ((n + N0).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (n + N0)
    change ‖(1 : ℝ) / ((((n + N0).factorial : ℤ) + b (n + N0) : ℤ) : ℝ)‖ ≤
      (2 : ℝ) / ((n + N0).factorial : ℝ)
    rw [Real.norm_of_nonneg (div_nonneg (by norm_num) (le_of_lt hden_pos))]
    rw [div_le_div_iff₀ hden_pos hfact_pos]
    push_cast at hden_ge ⊢
    linarith
  have hf_sum : Summable f := (summable_nat_add_iff N0).mp htail_sum
  have hsplit : (∑ n ∈ Finset.range N0, f n) + (∑' n : ℕ, f (n + N0)) = ∑' n : ℕ, f n :=
    hf_sum.sum_add_tsum_nat_add N0
  have hirr_tail : Irrational (∑' n : ℕ, f (n + N0)) :=
    htail B N0 (fun n => b (n + N0)) hB1 hBN0 (fun n => ⟨hb_nz (n + N0), hb_abs (n + N0)⟩)
  let q : ℚ := ∑ n ∈ Finset.range N0, (1 : ℚ) / (((n.factorial : ℤ) + b n : ℤ) : ℚ)
  have hq : (q : ℝ) = ∑ n ∈ Finset.range N0, f n := by
    simp only [q, f, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_intCast]
  have hgoal : Irrational ((q : ℝ) + ∑' n : ℕ, f (n + N0)) := hirr_tail.ratCast_add q
  rw [hq, hsplit] at hgoal
  simpa [f] using hgoal

end Erdos264R2H3

theorem OMA.solution : OMA.R_Erdos264_erdos_264_parts_ii_R2.H3 :=
  Erdos264R2H3.prove_H3
