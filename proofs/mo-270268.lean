import OMAStatements.S_mo_270268

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270268.main) := by
  intro h
  obtain ⟨x, -⟩ := h Empty (0 : Measure Empty) id
    (fun _ _ ⟨x, _⟩ => x.elim) continuous_id
    ⟨MeasurePreserving.id 0, ⟨fun _ _ _ => by simp [Filter.eventuallyConst_set]⟩⟩
  exact x.elim
