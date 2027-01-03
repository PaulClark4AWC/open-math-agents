import OMAReductions.R_oeis_a088110_R1

-- Reduction oeis-a088110.R1.H2.R1 of the step oeis-a088110.R1.H2
-- (n with 2^n + n and 2^n - n both noncomposite,
-- n mod 420 in 105, 129, 135, 159, 165, 171, 189, 201).
-- Credit: @PaulClark4AWC
--
-- What is proved here, with no gaps:
--   * every q in Q = 11, 13, 17, 19, 29, 31, 37, 41, 43, 61, 71, 73, 109, 113, 127, 151, 181,
--     211, 241, 281, 331, 337, 421, 433 satisfies 2^2520 ≡ 1 (mod q), so 2^n ≡ 2^(n mod 2520) (mod q);
--   * for n ≥ 10 we have q ≤ 433 < 2^n - n, so a term n of the set must avoid
--     q ∣ 2^n + n and q ∣ 2^n - n for every q in Q, i.e. n avoids two residue classes mod q
--     inside each class mod 2520.
-- The 24 primes are coprime to 2520, so within each class mod 420 this removes the fraction
-- 1 - ∏ (1 - 2/q) ≈ 67.0% of all n (exact density by the Chinese remainder theorem).
-- What is left: the surviving n, split by n mod 420 into H1 (105, 129, 135, 159)
-- and H2 (165, 171, 189, 201).

namespace OMA.R_oeis_a088110_R1_H2_R1

open OMA.S_oeis_a088110

/-- Finitely many terms with `n % 420 ∈ {105, 129, 135, 159}` that survive the sieve by the 24 primes. -/
def H1 : Prop :=
  {n : ℕ | n ∈ S ∧ n % 420 ∈ ([105, 129, 135, 159] : List ℕ) ∧
    ∀ q ∈ ([11, 13, 17, 19, 29, 31, 37, 41, 43, 61, 71, 73, 109, 113, 127, 151, 181, 211, 241,
      281, 331, 337, 421, 433] : List ℕ),
      (2 ^ (n % 2520) + n) % q ≠ 0 ∧ 2 ^ (n % 2520) % q ≠ n % q}.Finite

/-- Finitely many terms with `n % 420 ∈ {165, 171, 189, 201}` that survive the sieve by the 24 primes. -/
def H2 : Prop :=
  {n : ℕ | n ∈ S ∧ n % 420 ∈ ([165, 171, 189, 201] : List ℕ) ∧
    ∀ q ∈ ([11, 13, 17, 19, 29, 31, 37, 41, 43, 61, 71, 73, 109, 113, 127, 151, 181, 211, 241,
      281, 331, 337, 421, 433] : List ℕ),
      (2 ^ (n % 2520) + n) % q ≠ 0 ∧ 2 ^ (n % 2520) % q ≠ n % q}.Finite

theorem pow_period_q (n q : ℕ) (hq : 2 ^ 2520 % q = 1) :
    2 ^ n % q = 2 ^ (n % 2520) % q := by
  have h1 : (2 ^ 2520) ^ (n / 2520) % q = 1 % q := by rw [Nat.pow_mod, hq, one_pow]
  calc 2 ^ n % q = ((2 ^ 2520) ^ (n / 2520) * 2 ^ (n % 2520)) % q := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ = ((2 ^ 2520) ^ (n / 2520) % q * (2 ^ (n % 2520) % q)) % q := Nat.mul_mod _ _ _
    _ = (1 % q * (2 ^ (n % 2520) % q)) % q := by rw [h1]
    _ = 2 ^ (n % 2520) % q := by rw [← Nat.mul_mod, one_mul]

theorem big10 (n : ℕ) (hn : 10 ≤ n) : n + 433 < 2 ^ n := by
  have h1 := Nat.lt_two_pow_self (n := n - 10)
  have h2 : 2 ^ n = 2 ^ (n - 10) * 1024 := by
    rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, ← pow_add]
    congr 1
    omega
  omega

theorem sieve (n q : ℕ) (hn : 10 ≤ n) (hS : n ∈ S) (hq : 2 ^ 2520 % q = 1)
    (hq2 : 2 ≤ q) (hq433 : q ≤ 433) :
    (2 ^ (n % 2520) + n) % q ≠ 0 ∧ 2 ^ (n % 2520) % q ≠ n % q := by
  obtain ⟨h1, h2⟩ := hS
  have hb := big10 n hn
  have hp := pow_period_q n q hq
  constructor
  · intro h
    apply OMA.R_oeis_a088110_R1.nc_ndvd h1 hq2 (by omega)
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hp, ← Nat.add_mod]
    exact h
  · intro h
    apply OMA.R_oeis_a088110_R1.nc_ndvd h2 hq2 (by omega)
    apply (Nat.modEq_iff_dvd' (by omega)).mp
    show n % q = 2 ^ n % q
    rw [hp, h]

theorem sieve_all (n : ℕ) (hn : 10 ≤ n) (hS : n ∈ S) :
    ∀ q ∈ ([11, 13, 17, 19, 29, 31, 37, 41, 43, 61, 71, 73, 109, 113, 127, 151, 181, 211, 241,
      281, 331, 337, 421, 433] : List ℕ),
      (2 ^ (n % 2520) + n) % q ≠ 0 ∧ 2 ^ (n % 2520) % q ≠ n % q := by
  intro q hq
  have hQall : ∀ q ∈ ([11, 13, 17, 19, 29, 31, 37, 41, 43, 61, 71, 73, 109, 113, 127, 151, 181,
      211, 241, 281, 331, 337, 421, 433] : List ℕ), 2 ^ 2520 % q = 1 ∧ 2 ≤ q ∧ q ≤ 433 := by
    decide +kernel
  have hQ := hQall q hq
  exact sieve n q hn hS hQ.1 hQ.2.1 hQ.2.2

theorem main : H1 → H2 → OMA.R_oeis_a088110_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a088110_R1.H2
  apply Set.Finite.subset (((Set.finite_Iio 10).union h1).union h2)
  rintro n ⟨hS, hm⟩
  by_cases hn : n < 10
  · left; left; exact hn
  have hs := sieve_all n (by omega) hS
  have hm' : n % 420 ∈ ([105, 129, 135, 159] : List ℕ) ∨ n % 420 ∈ ([165, 171, 189, 201] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    omega
  rcases hm' with hm' | hm'
  · left; right; exact ⟨hS, hm', hs⟩
  · right; exact ⟨hS, hm', hs⟩

end OMA.R_oeis_a088110_R1_H2_R1
