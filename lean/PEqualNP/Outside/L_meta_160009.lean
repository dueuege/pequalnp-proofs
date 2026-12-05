import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160009 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12302614457363442346 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        { op := .and, inputs := [3, 5] },
        { op := .or, inputs := [6, 1] },
        { op := .not, inputs := [7] },
        { op := .and, inputs := [8, 4] },
        { op := .or, inputs := [9, 0] },
        { op := .or, inputs := [10, 9] }
      ]
      output := 11 }
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel