import OMAReductions.R_mo_461569_R1_H2_R1
import Mathlib

/-!
# Exponent classes modulo `60`

Source: https://mathoverflow.net/questions/461569

Step `mo-461569.R1.H2.R1.H2` asks that `n^2 ≠ 100 * (10^a + 10^b) + 16` when
`(a mod 12, b mod 12)` is one of sixteen pairs. Each of the primes
`M ∈ {31, 41, 61, 211, 2161, 3541, 9901}` divides `10^60 - 1`, so modulo `M` the right side
depends only on `a mod 60` and `b mod 60`. The sixteen pairs modulo `12` lift to `400` pairs
modulo `60`. For `394` of them one of these primes has no square congruent to the right side,
checked in the kernel (theorem `classes`). Six pairs modulo `60` survive:
`H1` keeps `(29, 29), (29, 59), (59, 29), (59, 59)` and `H2` keeps `(56, 59), (59, 56)`.
-/

namespace OMA.R_mo_461569_R1_H2_R1_H2_R1

/-- No square hits the class of `100 * (10^a + 10^b) + 16` modulo `M`. -/
private def bad (M a b : ℕ) : Bool :=
  (List.range M).all fun x => (x * x) % M != (100 * (10 ^ a + 10 ^ b) + 16) % M

private lemma bad_sound {M a b n A B : ℕ} (hM : 1 < M) (h60 : 10 ^ 60 % M = 1)
    (ha : A % 60 = a) (hb : B % 60 = b) (hbad : bad M a b = true) :
    n ^ 2 ≠ 100 * (10 ^ A + 10 ^ B) + 16 := by
  intro heq
  have hp : ∀ k, 10 ^ k % M = 10 ^ (k % 60) % M := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k 60, pow_add, pow_mul, Nat.mul_mod,
      Nat.pow_mod (10 ^ 60), h60, one_pow, Nat.mod_eq_of_lt hM, mul_one, Nat.mod_mod]
  have e1 : 10 ^ A ≡ 10 ^ a [MOD M] := by unfold Nat.ModEq; rw [hp A, ha]
  have e2 : 10 ^ B ≡ 10 ^ b [MOD M] := by unfold Nat.ModEq; rw [hp B, hb]
  have eR : 100 * (10 ^ A + 10 ^ B) + 16 ≡ 100 * (10 ^ a + 10 ^ b) + 16 [MOD M] :=
    ((Nat.ModEq.refl 100).mul (e1.add e2)).add rfl
  have eL : (n % M) * (n % M) ≡ n ^ 2 [MOD M] := by
    rw [sq]
    exact (Nat.mod_modEq n M).mul (Nat.mod_modEq n M)
  rw [heq] at eL
  have hx := eL.trans eR
  unfold bad at hbad
  rw [List.all_eq_true] at hbad
  have h := hbad (n % M) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  simp only [bne_iff_ne, ne_eq] at h
  exact h hx

/-- The sixteen pairs modulo `12` of the step. -/
private def old16 : List (ℕ × ℕ) :=
  [(1, 5), (1, 11), (5, 1), (5, 5), (5, 7), (5, 8), (5, 11), (7, 5), (7, 11),
    (8, 5), (8, 11), (11, 1), (11, 5), (11, 7), (11, 8), (11, 11)]

/-- The six surviving pairs modulo `60`. -/
private def left6 : List (ℕ × ℕ) :=
  [(29, 29), (29, 59), (59, 29), (59, 59), (56, 59), (59, 56)]

/-- Every pair modulo `60` lies outside the step, survives, or fails a residue test. -/
private def cert : Bool :=
  (List.range 60).all fun a => (List.range 60).all fun b =>
    !(decide ((a % 12, b % 12) ∈ old16)) || decide ((a, b) ∈ left6) ||
    bad 31 a b || bad 41 a b || bad 61 a b || bad 211 a b || bad 2161 a b ||
    bad 3541 a b || bad 9901 a b

set_option maxHeartbeats 8000000 in
private lemma cert_true : cert = true := by
  decide +kernel

/-- The classes `(29, 29), (29, 59), (59, 29), (59, 59)` modulo `60`. -/
def H1 : Prop := ∀ n a b : ℕ, 375501 < n → b ≤ a →
  (a % 60, b % 60) ∈ ([(29, 29), (29, 59), (59, 29), (59, 59)] : List (ℕ × ℕ)) →
  n^2 ≠ 100*(10^a + 10^b) + 16

/-- The classes `(56, 59), (59, 56)` modulo `60`. -/
def H2 : Prop := ∀ n a b : ℕ, 375501 < n → b ≤ a →
  (a % 60, b % 60) ∈ ([(56, 59), (59, 56)] : List (ℕ × ℕ)) →
  n^2 ≠ 100*(10^a + 10^b) + 16

/-- The 394 lifted pairs modulo `60` that fail a quadratic residue test. -/
theorem classes (n a b : ℕ)
    (hin : (a % 12, b % 12) ∈ old16) (hout : (a % 60, b % 60) ∉ left6) :
    n^2 ≠ 100*(10^a + 10^b) + 16 := by
  have hc := cert_true
  simp only [cert, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not] at hc
  have ha : a % 60 % 12 = a % 12 := Nat.mod_mod_of_dvd a (by norm_num)
  have hb : b % 60 % 12 = b % 12 := Nat.mod_mod_of_dvd b (by norm_num)
  rcases hc (a % 60) (Nat.mod_lt a (by norm_num)) (b % 60) (Nat.mod_lt b (by norm_num)) with
    ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact absurd (by rw [ha, hb]; exact hin) h
  · exact absurd h hout
  · exact bad_sound (by norm_num) (by norm_num) rfl rfl h
  · exact bad_sound (by norm_num) (by norm_num) rfl rfl h
  · exact bad_sound (by norm_num) (by norm_num) rfl rfl h
  · exact bad_sound (by norm_num) (by norm_num) rfl rfl h
  · exact bad_sound (by norm_num) (by norm_num) rfl rfl h
  · exact bad_sound (by norm_num) (by norm_num) rfl rfl h
  · exact bad_sound (by norm_num) (by norm_num) rfl rfl h

theorem main : H1 → H2 → OMA.R_mo_461569_R1_H2_R1.H2 := by
  intro h1 h2 n a b hn hab hin
  by_cases h6 : (a % 60, b % 60) ∈ left6
  · simp only [left6, List.mem_cons, List.not_mem_nil, or_false] at h6
    rcases h6 with h | h | h | h | h | h
    · exact h1 n a b hn hab (by rw [h]; simp)
    · exact h1 n a b hn hab (by rw [h]; simp)
    · exact h1 n a b hn hab (by rw [h]; simp)
    · exact h1 n a b hn hab (by rw [h]; simp)
    · exact h2 n a b hn hab (by rw [h]; simp)
    · exact h2 n a b hn hab (by rw [h]; simp)
  · exact classes n a b (by simpa [old16] using hin) h6

end OMA.R_mo_461569_R1_H2_R1_H2_R1
