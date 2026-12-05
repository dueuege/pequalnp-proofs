import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159957 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446567464401633280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [4, 2] },
        { op := .or, inputs := [6, 5] },
        { op := .and, inputs := [2, 0] },
        { op := .not, inputs := [6] },
        { op := .and, inputs := [8, 9] },
        { op := .not, inputs := [10] },
        { op := .and, inputs := [7, 11] }
      ]
      output := 12 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel
