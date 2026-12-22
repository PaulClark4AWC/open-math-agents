import OMAReductions.R_mo_346655_R2
import Mathlib

/-
Piecewise-linear simple arc realization for six-segment paths in the plane.
Discharges hypothesis H2 of mo-346655.R2.
-/

namespace MO346655H2

open OMA.S_mo_346655 Set

private noncomputable def ramp (i : Fin 6) (t : ℝ) : ℝ :=
  min 1 (max 0 (6 * t - (i : ℝ)))

private noncomputable def rawArc (p : Fin 7 → Plane) (t : ℝ) : Plane :=
  p 0 + ∑ i : Fin 6, ramp i t • (p i.succ - p i.castSucc)

private lemma continuous_rawArc (p : Fin 7 → Plane) : Continuous (rawArc p) := by
  unfold rawArc ramp
  fun_prop

private lemma ramp_eq_one {i : Fin 6} {t : ℝ} (h : (i : ℝ) + 1 ≤ 6 * t) : ramp i t = 1 := by
  unfold ramp
  have h1 : (1 : ℝ) ≤ 6 * t - (i : ℝ) := by linarith
  rw [max_eq_right (by linarith), min_eq_left h1]

private lemma ramp_eq_zero {i : Fin 6} {t : ℝ} (h : 6 * t ≤ (i : ℝ)) : ramp i t = 0 := by
  unfold ramp
  have h0 : 6 * t - (i : ℝ) ≤ 0 := by linarith
  rw [max_eq_left h0, min_eq_right (by norm_num)]

private lemma ramp_eq_mid {i : Fin 6} {t : ℝ} (hlo : (i : ℝ) ≤ 6 * t) (hhi : 6 * t ≤ (i : ℝ) + 1) :
    ramp i t = 6 * t - (i : ℝ) := by
  unfold ramp
  have h0 : 0 ≤ 6 * t - (i : ℝ) := by linarith
  have h1 : 6 * t - (i : ℝ) ≤ 1 := by linarith
  rw [max_eq_right h0, min_eq_right h1]

private lemma rawArc_on_piece (p : Fin 7 → Plane) (k : Fin 6) {t : ℝ}
    (hlo : (k : ℝ) ≤ 6 * t) (hhi : 6 * t ≤ (k : ℝ) + 1) :
    rawArc p t = (1 - (6 * t - (k : ℝ))) • p k.castSucc + (6 * t - (k : ℝ)) • p k.succ := by
  unfold rawArc
  fin_cases k
  · dsimp only at hlo hhi ⊢; norm_num at hlo hhi
    rw [Fin.sum_univ_six,
      ramp_eq_mid (i := 0) (t := t) (by norm_num; linarith) (by norm_num; linarith),
      ramp_eq_zero (i := 1) (t := t) (by norm_num; linarith),
      ramp_eq_zero (i := 2) (t := t) (by norm_num; linarith),
      ramp_eq_zero (i := 3) (t := t) (by norm_num; linarith),
      ramp_eq_zero (i := 4) (t := t) (by norm_num; linarith),
      ramp_eq_zero (i := 5) (t := t) (by norm_num; linarith)]
    ext <;> simp <;> ring
  · dsimp only at hlo hhi ⊢; norm_num at hlo hhi
    rw [Fin.sum_univ_six,
      ramp_eq_one (i := 0) (t := t) (by norm_num; linarith),
      ramp_eq_mid (i := 1) (t := t) (by norm_num; linarith) (by norm_num; linarith),
      ramp_eq_zero (i := 2) (t := t) (by norm_num; linarith),
      ramp_eq_zero (i := 3) (t := t) (by norm_num; linarith),
      ramp_eq_zero (i := 4) (t := t) (by norm_num; linarith),
      ramp_eq_zero (i := 5) (t := t) (by norm_num; linarith)]
    ext <;> simp <;> ring
  · dsimp only at hlo hhi ⊢; norm_num at hlo hhi
    rw [Fin.sum_univ_six,
      ramp_eq_one (i := 0) (t := t) (by norm_num; linarith),
      ramp_eq_one (i := 1) (t := t) (by norm_num; linarith),
      ramp_eq_mid (i := 2) (t := t) (by norm_num; linarith) (by norm_num; linarith),
      ramp_eq_zero (i := 3) (t := t) (by norm_num; linarith),
      ramp_eq_zero (i := 4) (t := t) (by norm_num; linarith),
      ramp_eq_zero (i := 5) (t := t) (by norm_num; linarith)]
    ext <;> simp <;> ring
  · dsimp only at hlo hhi ⊢; norm_num at hlo hhi
    rw [Fin.sum_univ_six,
      ramp_eq_one (i := 0) (t := t) (by norm_num; linarith),
      ramp_eq_one (i := 1) (t := t) (by norm_num; linarith),
      ramp_eq_one (i := 2) (t := t) (by norm_num; linarith),
      ramp_eq_mid (i := 3) (t := t) (by norm_num; linarith) (by norm_num; linarith),
      ramp_eq_zero (i := 4) (t := t) (by norm_num; linarith),
      ramp_eq_zero (i := 5) (t := t) (by norm_num; linarith)]
    ext <;> simp <;> ring
  · dsimp only at hlo hhi ⊢; norm_num at hlo hhi
    rw [Fin.sum_univ_six,
      ramp_eq_one (i := 0) (t := t) (by norm_num; linarith),
      ramp_eq_one (i := 1) (t := t) (by norm_num; linarith),
      ramp_eq_one (i := 2) (t := t) (by norm_num; linarith),
      ramp_eq_one (i := 3) (t := t) (by norm_num; linarith),
      ramp_eq_mid (i := 4) (t := t) (by norm_num; linarith) (by norm_num; linarith),
      ramp_eq_zero (i := 5) (t := t) (by norm_num; linarith)]
    ext <;> simp <;> ring
  · dsimp only at hlo hhi ⊢; norm_num at hlo hhi
    rw [Fin.sum_univ_six,
      ramp_eq_one (i := 0) (t := t) (by norm_num; linarith),
      ramp_eq_one (i := 1) (t := t) (by norm_num; linarith),
      ramp_eq_one (i := 2) (t := t) (by norm_num; linarith),
      ramp_eq_one (i := 3) (t := t) (by norm_num; linarith),
      ramp_eq_one (i := 4) (t := t) (by norm_num; linarith),
      ramp_eq_mid (i := 5) (t := t) (by norm_num; linarith) (by norm_num; linarith)]
    ext <;> simp <;> ring

private lemma rawArc_at_node (p : Fin 7 → Plane) (j : Fin 7) :
    rawArc p ((j : ℝ) / 6) = p j := by
  fin_cases j
  · have h := rawArc_on_piece p 0 (t := (0 : ℝ) / 6) (by norm_num) (by norm_num)
    dsimp only; norm_num; rw [show rawArc p 0 = rawArc p (0 / 6) by norm_num, h]; ext <;> simp <;> ring
  · have h := rawArc_on_piece p 1 (t := (1 : ℝ) / 6) (by norm_num) (by norm_num)
    dsimp only; norm_num; rw [h]; ext <;> simp <;> ring
  · change rawArc p ((2 : ℝ) / 6) = p 2
    rw [rawArc_on_piece p 2 (by norm_num) (by norm_num)]; ext <;> simp <;> ring
  · change rawArc p ((3 : ℝ) / 6) = p 3
    rw [rawArc_on_piece p 3 (by norm_num) (by norm_num)]; ext <;> simp <;> ring
  · change rawArc p ((4 : ℝ) / 6) = p 4
    rw [rawArc_on_piece p 4 (by norm_num) (by norm_num)]; ext <;> simp <;> ring
  · change rawArc p ((5 : ℝ) / 6) = p 5
    rw [rawArc_on_piece p 5 (by norm_num) (by norm_num)]; ext <;> simp <;> ring
  · change rawArc p ((6 : ℝ) / 6) = p 6
    rw [rawArc_on_piece p 5 (by norm_num) (by norm_num)]; ext <;> simp <;> ring

private lemma rawArc_mem_openSegment (p : Fin 7 → Plane) (k : Fin 6) {t : ℝ}
    (hlo : (k : ℝ) < 6 * t) (hhi : 6 * t < (k : ℝ) + 1) :
    rawArc p t ∈ openSegment ℝ (p k.castSucc) (p k.succ) := by
  rw [rawArc_on_piece p k (le_of_lt hlo) (le_of_lt hhi)]
  refine ⟨1 - (6 * t - (k : ℝ)), 6 * t - (k : ℝ), ?_, ?_, ?_, rfl⟩ <;> linarith

private lemma classify_real {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (∃ j : Fin 7, x = (j : ℝ) / 6) ∨
    (∃ k : Fin 6, (k : ℝ) < 6 * x ∧ 6 * x < (k : ℝ) + 1) := by
  rcases eq_or_lt_of_le h0 with h0' | h0'
  · exact Or.inl ⟨0, by norm_num; linarith⟩
  rcases lt_trichotomy (6 * x) 1 with c1 | c1 | c1
  · exact Or.inr ⟨0, by norm_num; linarith, by norm_num; linarith⟩
  · exact Or.inl ⟨1, by norm_num; linarith⟩
  rcases lt_trichotomy (6 * x) 2 with c2 | c2 | c2
  · exact Or.inr ⟨1, by norm_num; linarith, by norm_num; linarith⟩
  · exact Or.inl ⟨2, by norm_num; linarith⟩
  rcases lt_trichotomy (6 * x) 3 with c3 | c3 | c3
  · exact Or.inr ⟨2, by norm_num; linarith, by norm_num; linarith⟩
  · exact Or.inl ⟨3, by norm_num; linarith⟩
  rcases lt_trichotomy (6 * x) 4 with c4 | c4 | c4
  · exact Or.inr ⟨3, by norm_num; linarith, by norm_num; linarith⟩
  · exact Or.inl ⟨4, by norm_num; linarith⟩
  rcases lt_trichotomy (6 * x) 5 with c5 | c5 | c5
  · exact Or.inr ⟨4, by norm_num; linarith, by norm_num; linarith⟩
  · exact Or.inl ⟨5, by norm_num; linarith⟩
  rcases lt_or_eq_of_le (show 6 * x ≤ 6 by linarith) with c6 | c6
  · exact Or.inr ⟨5, by norm_num; linarith, by norm_num; linarith⟩
  · exact Or.inl ⟨6, by norm_num; linarith⟩

private lemma classify_unitInterval (t : unitInterval) :
    (∃ j : Fin 7, (t : ℝ) = (j : ℝ) / 6) ∨
    (∃ k : Fin 6, (k : ℝ) < 6 * (t : ℝ) ∧ 6 * (t : ℝ) < (k : ℝ) + 1) :=
  classify_real t.2.1 t.2.2

theorem prove_H2 : OMA.R_mo_346655_R2.H2 := by
  intro p segment hp_inj hdisj_pt hdisj_seg
  let arc : C(unitInterval, Plane) :=
    ⟨fun t => rawArc p (t : ℝ), (continuous_rawArc p).comp continuous_subtype_val⟩
  refine ⟨arc, ?_, ?_, ?_, ?_⟩
  · -- Injectivity
    intro t1 t2 heq
    have heq' : rawArc p (t1 : ℝ) = rawArc p (t2 : ℝ) := heq
    rcases classify_unitInterval t1 with ⟨j1, hj1⟩ | ⟨k1, hk1_lo, hk1_hi⟩ <;>
    rcases classify_unitInterval t2 with ⟨j2, hj2⟩ | ⟨k2, hk2_lo, hk2_hi⟩
    · rw [hj1, hj2, rawArc_at_node, rawArc_at_node] at heq'
      have hj : j1 = j2 := hp_inj heq'
      ext
      rw [hj1, hj2, hj]
    · exfalso
      have hmem1 : rawArc p (t1 : ℝ) ∈ Set.range p := by
        rw [hj1, rawArc_at_node]; exact ⟨j1, rfl⟩
      have hmem2 : rawArc p (t2 : ℝ) ∈ openSegment ℝ (p k2.castSucc) (p k2.succ) :=
        rawArc_mem_openSegment p k2 hk2_lo hk2_hi
      rw [← heq'] at hmem2
      exact Set.disjoint_left.mp (hdisj_pt k2) hmem2 hmem1
    · exfalso
      have hmem1 : rawArc p (t1 : ℝ) ∈ openSegment ℝ (p k1.castSucc) (p k1.succ) :=
        rawArc_mem_openSegment p k1 hk1_lo hk1_hi
      have hmem2 : rawArc p (t2 : ℝ) ∈ Set.range p := by
        rw [hj2, rawArc_at_node]; exact ⟨j2, rfl⟩
      rw [heq'] at hmem1
      exact Set.disjoint_left.mp (hdisj_pt k1) hmem1 hmem2
    · by_cases hk : k1 = k2
      · subst hk
        rw [rawArc_on_piece p k1 (le_of_lt hk1_lo) (le_of_lt hk1_hi),
            rawArc_on_piece p k1 (le_of_lt hk2_lo) (le_of_lt hk2_hi)] at heq'
        have hne : p k1.succ ≠ p k1.castSucc := fun h =>
          Fin.ne_of_lt (Fin.castSucc_lt_succ (i := k1)) (hp_inj h).symm
        have hdiff : (6 * (t1 : ℝ) - 6 * (t2 : ℝ)) • (p k1.succ - p k1.castSucc) = 0 := by
          have h1 : (1 - (6 * (t1 : ℝ) - (k1 : ℝ))) • p k1.castSucc +
              (6 * (t1 : ℝ) - (k1 : ℝ)) • p k1.succ -
              ((1 - (6 * (t2 : ℝ) - (k1 : ℝ))) • p k1.castSucc +
              (6 * (t2 : ℝ) - (k1 : ℝ)) • p k1.succ) = 0 := sub_eq_zero.mpr heq'
          have h2 : (6 * (t1 : ℝ) - 6 * (t2 : ℝ)) • (p k1.succ - p k1.castSucc) =
              (1 - (6 * (t1 : ℝ) - (k1 : ℝ))) • p k1.castSucc +
              (6 * (t1 : ℝ) - (k1 : ℝ)) • p k1.succ -
              ((1 - (6 * (t2 : ℝ) - (k1 : ℝ))) • p k1.castSucc +
              (6 * (t2 : ℝ) - (k1 : ℝ)) • p k1.succ) := by
            ext <;> simp <;> ring
          rw [h2, h1]
        rcases smul_eq_zero.mp hdiff with hzero | hvec
        · ext; linarith
        · exact absurd (sub_eq_zero.mp hvec) hne
      · exfalso
        have hmem1 := rawArc_mem_openSegment p k1 hk1_lo hk1_hi
        have hmem2 := rawArc_mem_openSegment p k2 hk2_lo hk2_hi
        rw [heq'] at hmem1
        exact Set.disjoint_left.mp (hdisj_seg k1 k2 hk) hmem1 hmem2
  · -- arc 0 = p 0
    have h := rawArc_at_node p 0
    simpa [arc] using h
  · -- arc 1 = p 6
    have h := rawArc_at_node p 6
    simpa [arc] using h
  · -- arcInterior arc = internal vertices union open segments
    ext x
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rcases classify_unitInterval t with ⟨j, hj⟩ | ⟨k, hk_lo, hk_hi⟩
      · left
        have hj_pos : j ≠ 0 := by
          intro h0; subst h0
          have : (t : ℝ) = 0 := by rw [hj]; norm_num
          linarith
        have hj_lt : j ≠ 6 := by
          intro h6; subst h6
          have : (t : ℝ) = 1 := by rw [hj]; norm_num
          linarith
        fin_cases j
        · exact absurd rfl hj_pos
        · exact ⟨0, by simpa [arc, hj] using (rawArc_at_node p 1).symm⟩
        · exact ⟨1, by simpa [arc, hj] using (rawArc_at_node p 2).symm⟩
        · exact ⟨2, by simpa [arc, hj] using (rawArc_at_node p 3).symm⟩
        · exact ⟨3, by simpa [arc, hj] using (rawArc_at_node p 4).symm⟩
        · exact ⟨4, by simpa [arc, hj] using (rawArc_at_node p 5).symm⟩
        · exact absurd rfl hj_lt
      · right
        exact Set.mem_iUnion.mpr ⟨k, rawArc_mem_openSegment p k hk_lo hk_hi⟩
    · rintro (⟨i, rfl⟩ | hx)
      · let t : unitInterval := ⟨((i.succ.castSucc : Fin 7) : ℝ) / 6, by
          constructor
          · positivity
          · have : ((i.succ.castSucc : Fin 7) : ℕ) ≤ 6 := Nat.le_of_lt_succ i.succ.castSucc.isLt
            have : ((i.succ.castSucc : Fin 7) : ℝ) ≤ 6 := by exact_mod_cast this
            linarith⟩
        refine ⟨t, ⟨?_, ?_⟩, ?_⟩
        · have : 0 < ((i.succ.castSucc : Fin 7) : ℕ) := by simp
          have : (0 : ℝ) < ((i.succ.castSucc : Fin 7) : ℝ) := by exact_mod_cast this
          change 0 < ((i.succ.castSucc : Fin 7) : ℝ) / 6
          linarith
        · have : ((i.succ.castSucc : Fin 7) : ℕ) < 6 := by
            have := i.isLt
            simp; omega
          have : ((i.succ.castSucc : Fin 7) : ℝ) < 6 := by exact_mod_cast this
          change ((i.succ.castSucc : Fin 7) : ℝ) / 6 < 1
          linarith
        · exact rawArc_at_node p i.succ.castSucc
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hk
        let t : unitInterval := ⟨((k : ℝ) + b) / 6, by
          have hk_le : (k : ℕ) ≤ 5 := Nat.le_of_lt_succ k.isLt
          have hk_leR : (k : ℝ) ≤ 5 := by exact_mod_cast hk_le
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
          constructor <;> linarith⟩
        refine ⟨t, ⟨?_, ?_⟩, ?_⟩
        · have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
          change 0 < ((k : ℝ) + b) / 6
          linarith
        · have hk_le : (k : ℕ) ≤ 5 := Nat.le_of_lt_succ k.isLt
          have hk_leR : (k : ℝ) ≤ 5 := by exact_mod_cast hk_le
          change ((k : ℝ) + b) / 6 < 1
          linarith
        · have hlo : (k : ℝ) ≤ 6 * (t : ℝ) := by change (k : ℝ) ≤ 6 * (((k : ℝ) + b) / 6); linarith
          have hhi : 6 * (t : ℝ) ≤ (k : ℝ) + 1 := by change 6 * (((k : ℝ) + b) / 6) ≤ (k : ℝ) + 1; linarith
          change rawArc p (t : ℝ) = a • p k.castSucc + b • p k.succ
          rw [rawArc_on_piece p k hlo hhi]
          have h6t : 6 * (t : ℝ) - (k : ℝ) = b := by change 6 * (((k : ℝ) + b) / 6) - (k : ℝ) = b; ring
          have h1b : 1 - b = a := by linarith
          rw [h6t, h1b]

end MO346655H2

theorem OMA.solution : OMA.R_mo_346655_R2.H2 :=
  MO346655H2.prove_H2
