import OMAStatements.S_mo_228748

-- Proof of mo-228748.
-- Credit: @PaulClark4AWC

theorem OMA.solution : type_of% @OMA.S_mo_228748.main := by
  intro A B _ _ hB
  have key : ∀ f : (A × ZMod 3) →+ B, ∀ z : ZMod 3, f (0, z) = 0 := by
    intro f z
    have hz : ∀ w : ZMod 3, (3 : ℕ) • w = 0 := by decide
    have h3 : (3 : ℕ) • ((0 : A), z) = 0 := by
      ext
      · simp
      · exact hz z
    have h := map_nsmul f 3 ((0 : A), z)
    have e3 : (3 : ℕ) • f (0, z) = (f (0, z) + f (0, z)) + f (0, z) := by abel
    rw [h3, map_zero, e3, hB, zero_add] at h
    exact h.symm
  have split : ∀ f : (A × ZMod 3) →+ B, ∀ p : A × ZMod 3, f p = f (AddMonoidHom.inl A (ZMod 3) p.1) := by
    intro f p
    have e : p = (p.1, 0) + (0, p.2) := by ext <;> simp
    rw [e, map_add, key f, add_zero]
    simp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro f g hfg
    ext p
    rw [split f p, split g p]
    exact DFunLike.congr_fun hfg p.1
  · intro φ
    refine ⟨φ.comp (AddMonoidHom.fst A (ZMod 3)), ?_⟩
    ext a
    simp
  · intro h
    obtain ⟨a, ha⟩ := h (0, 1)
    rw [AddMonoidHom.inl_apply, Prod.ext_iff] at ha
    have h2 : (0 : ZMod 3) = 1 := ha.2
    exact absurd h2 (by decide)
