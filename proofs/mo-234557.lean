import OMAStatements.S_mo_234557

-- Proof of mo-234557.
-- Credit: @PaulClark4AWC

theorem OMA.solution : type_of% @OMA.S_mo_234557.main := by
  intro A B C _ _ _ a i hex
  constructor
  · intro hinj n
    ext y
    have h0 : i n (a n y) = 0 := (hex n (a n y)).mpr ⟨y, rfl⟩
    have : i n (a n y) = i n 0 := by rw [h0, map_zero]
    simpa using hinj n this
  · intro ha n
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (hex n x).mp hx
    rw [ha n]
    rfl
