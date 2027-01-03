import OMAReductions.R_oeis_a056851_R1_H2_R1_H1_R1_H2_R1

-- Reduction oeis-a056851.R1.H2.R1.H1.R1.H2.R1.H2.R1 of the step oeis-a056851.R1.H2.R1.H1.R1.H2.R1.H2
-- (odd n > 600 with n ≡ 0 mod 9 in the surviving classes: n^3 - n is never k! for k ≥ 8).
-- Credit: @PaulClark4AWC
--
-- What is proved here, with no gaps:
--   * k = 8, ..., 14: n^3 - n is increasing and jumps over k!
--     (34, 71, 153, 341, 782, 1839, 4434 fall short and the next values overshoot);
--   * for k ≥ 15, 15! = 2^11 * 3^6 * 5^3 * 7^2 * 11 * 13 divides (n - 1) n (n + 1), so
--     n ≡ ±1 (mod 1024), n ≡ 0 (mod 729) (since 3 divides neither n - 1 nor n + 1),
--     n ≡ 0, ±1 (mod 125), n ≡ 0, ±1 (mod 49), n ≡ 0, ±1 (mod 11) and n ≡ 0, ±1 (mod 13).
-- What is left: k ≥ 15 in the surviving classes, split by n mod 13 into H1 to H3.

namespace OMA.R_oeis_a056851_R1_H2_R1_H1_R1_H2_R1_H2_R1

theorem cube_sub_eq (n : ℕ) : n ^ 3 - n = (n - 1) * n * (n + 1) := by
  cases n with
  | zero => simp
  | succ n =>
    apply (Nat.sub_eq_iff_eq_add (Nat.le_self_pow (by decide) _)).2
    simp only [Nat.add_sub_cancel]
    ring

theorem cube_sub_mono {a b : ℕ} (h : a ≤ b) : a ^ 3 - a ≤ b ^ 3 - b := by
  rw [cube_sub_eq, cube_sub_eq]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le_sub_right h 1) h) (Nat.add_le_add_right h 1)

theorem skip (n A F : ℕ) (hA : A ^ 3 - A < F) (hB : F < (A + 1) ^ 3 - (A + 1)) :
    n ^ 3 - n ≠ F := by
  intro h
  by_cases hn : n ≤ A
  · have := cube_sub_mono hn
    omega
  · have := cube_sub_mono (show A + 1 ≤ n by omega)
    omega

theorem cast_zero15 (m n k : ℕ) (hm : m ∣ Nat.factorial 15) (hk : 15 ≤ k)
    (h : n ^ 3 - n = k.factorial) : (n : ZMod m) ^ 3 - (n : ZMod m) = 0 := by
  have hle : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
  obtain ⟨c, hc⟩ := hm.trans (Nat.factorial_dvd_factorial hk)
  have e : ((n ^ 3 - n : ℕ) : ZMod m) = 0 := by
    rw [h, hc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [Nat.cast_sub hle, Nat.cast_pow] at e
  exact e

theorem d2048 (n k : ℕ) (hk : 15 ≤ k) (hp : n % 2 = 1) (h : n ^ 3 - n = k.factorial) :
    n % 1024 = 1 ∨ n % 1024 = 1023 := by
  have e := cast_zero15 2048 n k (by decide) hk h
  have key : ∀ a : ZMod 2048, a.val % 2 = 1 → a ^ 3 - a = 0 →
      a.val % 1024 = 1 ∨ a.val % 1024 = 1023 := by decide +kernel
  have hpar : (n : ZMod 2048).val % 2 = 1 := by
    rw [ZMod.val_natCast]
    omega
  have := key _ hpar e
  rw [ZMod.val_natCast] at this
  omega

theorem d729 (n k : ℕ) (hk : 15 ≤ k) (h9 : n % 9 = 0) (h : n ^ 3 - n = k.factorial) :
    n % 729 = 0 := by
  have e := cast_zero15 729 n k (by decide) hk h
  have key : ∀ a : ZMod 729, a.val % 9 = 0 → a ^ 3 - a = 0 → a.val = 0 := by decide +kernel
  have h9' : (n : ZMod 729).val % 9 = 0 := by
    rw [ZMod.val_natCast]
    omega
  have := key _ h9' e
  rwa [ZMod.val_natCast] at this

theorem d125 (n k : ℕ) (hk : 15 ≤ k) (h : n ^ 3 - n = k.factorial) :
    n % 125 = 0 ∨ n % 125 = 1 ∨ n % 125 = 124 := by
  have e := cast_zero15 125 n k (by decide) hk h
  have key : ∀ a : ZMod 125, a ^ 3 - a = 0 → a.val = 0 ∨ a.val = 1 ∨ a.val = 124 := by
    decide +kernel
  simpa only [ZMod.val_natCast] using key _ e

theorem d49 (n k : ℕ) (hk : 15 ≤ k) (h : n ^ 3 - n = k.factorial) :
    n % 49 = 0 ∨ n % 49 = 1 ∨ n % 49 = 48 := by
  have e := cast_zero15 49 n k (by decide) hk h
  have key : ∀ a : ZMod 49, a ^ 3 - a = 0 → a.val = 0 ∨ a.val = 1 ∨ a.val = 48 := by
    decide +kernel
  simpa only [ZMod.val_natCast] using key _ e

theorem d11 (n k : ℕ) (hk : 15 ≤ k) (h : n ^ 3 - n = k.factorial) :
    n % 11 = 0 ∨ n % 11 = 1 ∨ n % 11 = 10 := by
  have e := cast_zero15 11 n k (by decide) hk h
  have key : ∀ a : ZMod 11, a ^ 3 - a = 0 → a.val = 0 ∨ a.val = 1 ∨ a.val = 10 := by
    decide +kernel
  simpa only [ZMod.val_natCast] using key _ e

theorem d13 (n k : ℕ) (hk : 15 ≤ k) (h : n ^ 3 - n = k.factorial) :
    n % 13 = 0 ∨ n % 13 = 1 ∨ n % 13 = 12 := by
  have e := cast_zero15 13 n k (by decide) hk h
  have key : ∀ a : ZMod 13, a ^ 3 - a = 0 → a.val = 0 ∨ a.val = 1 ∨ a.val = 12 := by
    decide +kernel
  simpa only [ZMod.val_natCast] using key _ e

/-- Surviving classes with `n ≡ 0 (mod 13)`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 15 ≤ k → 600 < n → (n % 1024 = 1 ∨ n % 1024 = 1023) → n % 729 = 0 →
    (n % 125 = 0 ∨ n % 125 = 1 ∨ n % 125 = 124) → (n % 49 = 0 ∨ n % 49 = 1 ∨ n % 49 = 48) →
    (n % 11 = 0 ∨ n % 11 = 1 ∨ n % 11 = 10) → n % 13 = 0 → n ^ 3 - n ≠ k.factorial

/-- Surviving classes with `n ≡ 1 (mod 13)`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 15 ≤ k → 600 < n → (n % 1024 = 1 ∨ n % 1024 = 1023) → n % 729 = 0 →
    (n % 125 = 0 ∨ n % 125 = 1 ∨ n % 125 = 124) → (n % 49 = 0 ∨ n % 49 = 1 ∨ n % 49 = 48) →
    (n % 11 = 0 ∨ n % 11 = 1 ∨ n % 11 = 10) → n % 13 = 1 → n ^ 3 - n ≠ k.factorial

/-- Surviving classes with `n ≡ 12 (mod 13)`. -/
def H3 : Prop :=
  ∀ n k : ℕ, 15 ≤ k → 600 < n → (n % 1024 = 1 ∨ n % 1024 = 1023) → n % 729 = 0 →
    (n % 125 = 0 ∨ n % 125 = 1 ∨ n % 125 = 124) → (n % 49 = 0 ∨ n % 49 = 1 ∨ n % 49 = 48) →
    (n % 11 = 0 ∨ n % 11 = 1 ∨ n % 11 = 10) → n % 13 = 12 → n ^ 3 - n ≠ k.factorial

theorem main : H1 → H2 → H3 → OMA.R_oeis_a056851_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a056851_R1_H2_R1_H1_R1_H2_R1.H2
  intro n k hn hk hp _h128 h9 _h5 _h7 h
  by_cases hk14 : k ≤ 14
  · interval_cases k
    · exact skip n 34 _ (by decide) (by decide) h
    · exact skip n 71 _ (by decide) (by decide) h
    · exact skip n 153 _ (by decide) (by decide) h
    · exact skip n 341 _ (by decide) (by decide) h
    · exact skip n 782 _ (by decide) (by decide) h
    · exact skip n 1839 _ (by decide) (by decide) h
    · exact skip n 4434 _ (by decide) (by decide) h
  · have hk' : 15 ≤ k := by omega
    have hp' : n % 2 = 1 := Nat.odd_iff.mp hp
    have a2 := d2048 n k hk' hp' h
    have a3 := d729 n k hk' h9 h
    have a5 := d125 n k hk' h
    have a7 := d49 n k hk' h
    have a11 := d11 n k hk' h
    rcases d13 n k hk' h with a13 | a13 | a13
    · exact h1 n k hk' hn a2 a3 a5 a7 a11 a13 h
    · exact h2 n k hk' hn a2 a3 a5 a7 a11 a13 h
    · exact h3 n k hk' hn a2 a3 a5 a7 a11 a13 h

end OMA.R_oeis_a056851_R1_H2_R1_H1_R1_H2_R1_H2_R1
