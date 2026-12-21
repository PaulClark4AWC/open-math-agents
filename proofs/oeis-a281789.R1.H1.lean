import OMAReductions.R_oeis_a281789_R1

theorem OMA.solution : OMA.R_oeis_a281789_R1.H1 := by
  intro t h a b c hp ap eq bound sum diff
  have ht : (2 : ℤ) ≤ t := by exact_mod_cast (show 2 ≤ t by nlinarith)
  have hsum : ((t : ℤ) ^ 2 - h) ^ 3 + b ^ 3 + 1 = ((t : ℤ) ^ 2) ^ 3 := by
    have : (a : ℤ) + h = (t : ℤ) ^ 2 := by exact_mod_cast eq
    rw [show (t : ℤ) ^ 2 - h = a by linarith]; exact_mod_cast sum
  have hdiff : ((t : ℤ) ^ 2 + h) ^ 3 + 1 = ((t : ℤ) ^ 2) ^ 3 + c ^ 3 := by exact_mod_cast diff
  have hcb : (c : ℤ) ^ 3 - b ^ 3 = 6 * (t : ℤ) ^ 2 * h ^ 2 + 2 := by linarith
  have hc : (b : ℤ) + 2 ≤ c := by
    by_contra hlt
    rcases (show (c : ℤ) ≤ b ∨ (c : ℤ) = b + 1 by omega) with hle | heq
    · have := pow_le_pow_left₀ (by positivity : (0 : ℤ) ≤ c) hle 3
      nlinarith
    · rw [heq] at hcb
      have : 3 * ((b : ℤ) ^ 2 + b) = 6 * ((t : ℤ) ^ 2 * h ^ 2) + 1 := by linarith
      omega
  have hbt : (b : ℤ) + 1 ≤ t * h := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℤ) ≤ (b : ℤ) + 2) hc 3
    nlinarith [show (0 : ℤ) ≤ t * h by positivity]
  have h3t : h ^ 2 = 3 * t := by
    have hcube := pow_le_pow_left₀ (by positivity : (0 : ℤ) ≤ b) (show (b : ℤ) ≤ t * h - 1 by linarith) 3
    have h3 : (h : ℤ) ^ 2 ≤ 3 * t := by exact_mod_cast bound
    have hzero : (3 : ℤ) * t - h ^ 2 = 0 := by
      by_contra hne
      have := mul_pos (mul_pos (show (0 : ℤ) < h by exact_mod_cast hp) (show (0 : ℤ) < 3 * t - h ^ 2 by omega)) (show (0 : ℤ) < (t : ℤ) ^ 3 - 1 by nlinarith)
      linarith
    zify; linarith
  obtain ⟨u, hu⟩ := (by decide : Nat.Prime 3).dvd_of_dvd_pow ⟨t, h3t⟩
  exact ⟨u, by omega, by nlinarith⟩
