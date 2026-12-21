import OMAReductions.R_wpc_list_edge_colouring_conjecture_R3
import Mathlib.Combinatorics.Hall.Basic

/-
Hall peeling for thin subpalettes in list edge colouring.

Given a nonempty subpalette D contained in the union of lists of S such that at most |D| edges
of S touch D, pick a minimal nonempty subset D0 of D with the same property. Then the set T of
edges in S touching D0 satisfies Hall's marriage condition with respect to the restricted lists
L e ∩ D0, yielding a system of distinct private representatives inside D0.
-/

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_wpc_list_edge_colouring_conjecture_R3.H1 := by
  intro E S L D hDne hDsub hDcard
  let P : Finset ℕ → Prop := fun X =>
    X.Nonempty ∧ X ⊆ D ∧ (S.filter (fun e => (L e ∩ X).Nonempty)).card ≤ X.card
  have hex : ∃ n : ℕ, ∃ X : Finset ℕ, P X ∧ X.card = n :=
    ⟨D.card, D, ⟨hDne, Subset.rfl, hDcard⟩, rfl⟩
  let m := Nat.find hex
  obtain ⟨D₀, ⟨hD₀ne, hD₀subD, hD₀card⟩, hD₀m⟩ := Nat.find_spec hex
  have hmin : ∀ X : Finset ℕ, P X → D₀.card ≤ X.card := by
    intro X hPX
    rw [hD₀m]
    exact Nat.find_min' hex ⟨X, hPX, rfl⟩
  let T : Finset E := S.filter (fun e => (L e ∩ D₀).Nonempty)
  have hTleD₀ : T.card ≤ D₀.card := hD₀card
  have hTsub : T ⊆ S := filter_subset _ _
  have hTne : T.Nonempty := by
    obtain ⟨a, ha⟩ := hD₀ne
    have ha' : a ∈ S.biUnion L := hDsub (hD₀subD ha)
    obtain ⟨e, heS, haLe⟩ := mem_biUnion.mp ha'
    exact ⟨e, mem_filter.mpr ⟨heS, ⟨a, mem_inter.mpr ⟨haLe, ha⟩⟩⟩⟩
  let t : {e : E // e ∈ T} → Finset ℕ := fun e => L e.1 ∩ D₀
  have hHall : ∀ U : Finset {e : E // e ∈ T}, U.card ≤ (U.biUnion t).card := by
    intro U
    by_contra hlt
    push Not at hlt
    let B : Finset ℕ := U.biUnion t
    have hBltU : B.card < U.card := hlt
    have hBsub : B ⊆ D₀ := by
      intro x hx
      obtain ⟨e, _, hxe⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hxe).2
    have hUne : U.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hU0
      subst hU0
      simp at hlt
    have hBne : B.Nonempty := by
      obtain ⟨e, heU⟩ := hUne
      obtain ⟨a, ha⟩ := (mem_filter.mp e.2).2
      exact ⟨a, mem_biUnion.mpr ⟨e, heU, ha⟩⟩
    let D' : Finset ℕ := D₀ \ B
    have hD'card : D'.card = D₀.card - B.card := by
      simpa [D', inter_eq_left.mpr hBsub] using card_sdiff (s := B) (t := D₀)
    have hD'ne : D'.Nonempty := by
      by_contra hD'e
      rw [not_nonempty_iff_eq_empty] at hD'e
      have hBeq : B = D₀ := Subset.antisymm hBsub (sdiff_eq_empty_iff_subset.mp hD'e)
      have hUleT : U.card ≤ T.card := by
        have h1 : U.card ≤ (Finset.univ : Finset {e : E // e ∈ T}).card :=
          card_le_univ U
        simpa [Fintype.card_coe] using h1
      have : D₀.card < D₀.card := calc
        D₀.card = B.card := by rw [hBeq]
        _ < U.card := hBltU
        _ ≤ T.card := hUleT
        _ ≤ D₀.card := hTleD₀
      omega
    let Uimg : Finset E := U.image Subtype.val
    have hUimg_card : Uimg.card = U.card :=
      card_image_of_injective U Subtype.val_injective
    have hUimg_sub : Uimg ⊆ T := by
      intro e he
      obtain ⟨x, _, rfl⟩ := mem_image.mp he
      exact x.2
    have hT'sub : S.filter (fun e => (L e ∩ D').Nonempty) ⊆ T \ Uimg := by
      intro e he
      obtain ⟨heS, ⟨a, ha⟩⟩ := mem_filter.mp he
      obtain ⟨haLe, haD'⟩ := mem_inter.mp ha
      obtain ⟨haD₀, haNotB⟩ := mem_sdiff.mp haD'
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨heS, ⟨a, mem_inter.mpr ⟨haLe, haD₀⟩⟩⟩, ?_⟩
      intro heUimg
      obtain ⟨x, hxU, rfl⟩ := mem_image.mp heUimg
      exact haNotB (mem_biUnion.mpr ⟨x, hxU, mem_inter.mpr ⟨haLe, haD₀⟩⟩)
    have hT'card : (S.filter (fun e => (L e ∩ D').Nonempty)).card ≤ D'.card := by
      have h1 : (S.filter (fun e => (L e ∩ D').Nonempty)).card ≤ (T \ Uimg).card :=
        card_le_card hT'sub
      have h2 : (T \ Uimg).card = T.card - Uimg.card := by
        simpa [inter_eq_left.mpr hUimg_sub] using card_sdiff (s := Uimg) (t := T)
      have h3 : B.card ≤ D₀.card := card_le_card hBsub
      have h4 : U.card ≤ T.card := by
        rw [← hUimg_card]
        exact card_le_card hUimg_sub
      omega
    have hPD' : P D' := ⟨hD'ne, Subset.trans sdiff_subset hD₀subD, hT'card⟩
    have hge := hmin D' hPD'
    have hBpos : 0 < B.card := hBne.card_pos
    have hBle : B.card ≤ D₀.card := card_le_card hBsub
    omega
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  refine ⟨T, hTne, hTsub, fun e => if h : e ∈ T then f ⟨e, h⟩ else 0, ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ heq
    have h1 : e₁ ∈ T := he₁
    have h2 : e₂ ∈ T := he₂
    simp only [dif_pos h1, dif_pos h2] at heq
    exact congrArg Subtype.val (hfinj heq)
  · intro e he
    have hmem : f ⟨e, he⟩ ∈ L e ∩ D₀ := hfmem ⟨e, he⟩
    obtain ⟨hLe, hD₀e⟩ := mem_inter.mp hmem
    refine ⟨by simpa only [dif_pos he] using hLe, ?_⟩
    intro x hxS hxnotT hxin
    simp only [dif_pos he] at hxin
    exact hxnotT (mem_filter.mpr ⟨hxS, ⟨f ⟨e, he⟩, mem_inter.mpr ⟨hxin, hD₀e⟩⟩⟩)
