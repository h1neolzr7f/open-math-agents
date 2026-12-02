import OMAStatements.S_wp_farrell_jones_conjecture_on_whether_certain_assembly_maps_are_isomorphisms

-- Problem: Farrell–Jones conjecture on whether certain assembly maps are isomorphisms.
-- Upstream: formal-conjectures statements/wp-farrell-jones-conjecture-on-whether-certain-assembly-maps-are-isomorphisms.lean:0 (declaration OMA.S_wp_farrell_jones_conjecture_on_whether_certain_assembly_maps_are_isomorphisms.main)
-- Credit: @h1neolzr7f (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_wp_farrell_jones_conjecture_on_whether_certain_assembly_maps_are_isomorphisms

private noncomputable def fjPointEquiv : (PUnit →₀ ℤ) ≃ ℤ where
  toFun f := f PUnit.unit
  invFun n := Finsupp.single PUnit.unit n
  left_inv f := Finsupp.ext fun x => by
    cases x
    simp
  right_inv n := by simp

private noncomputable def mkIndiscreteCW (X : Type*) [Finite X] :
    letI : TopologicalSpace X := ⊤
    Topology.CWComplex (Set.univ : Set X) :=
  letI : TopologicalSpace X := ⊤
  letI : IndiscreteTopology X := ⟨rfl⟩
  Topology.CWComplex.mkFinite (Set.univ : Set X)
    (cell := fun n => match n with | 0 => X | _ + 1 => PEmpty)
    (map := fun n => match n with
      | 0 => fun x =>
        { toFun := fun _ => x
          invFun := fun _ => 0
          source := Metric.ball 0 1
          target := {x}
          map_source' := fun _ _ => Set.mem_singleton x
          map_target' := fun _ _ => Metric.mem_ball_self zero_lt_one
          left_inv' := fun u _ => Subsingleton.elim _ _
          right_inv' := fun _ hy => hy.symm }
      | _ + 1 => fun e => PEmpty.elim e)
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨1, fun n hn => by
      cases n with
      | zero => omega
      | succ _ => exact ⟨PEmpty.elim⟩⟩)
    (finite_cell := fun n => by
      cases n with
      | zero => exact inferInstance
      | succ _ => exact inferInstance)
    (source_eq := fun n i => by
      cases n with
      | zero => rfl
      | succ _ => exact PEmpty.elim i)
    (continuousOn := fun n i => by
      cases n with
      | zero => exact continuous_const.continuousOn
      | succ _ => exact PEmpty.elim i)
    (continuousOn_symm := fun n i => by
      cases n with
      | zero => exact continuous_const.continuousOn
      | succ _ => exact PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n₁, i₁⟩ _ ⟨n₂, i₂⟩ _ hne
      cases n₁ with
      | succ _ => exact PEmpty.elim i₁
      | zero =>
        cases n₂ with
        | succ _ => exact PEmpty.elim i₂
        | zero =>
          have hij : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
          refine Set.disjoint_left.2 fun _ hx1 hx2 => ?_
          rcases hx1 with ⟨_, _, rfl⟩
          rcases hx2 with ⟨_, _, h⟩
          exact hij h.symm)
    (mapsTo_iff_image_subset := fun n i => by
      cases n with
      | succ _ => exact PEmpty.elim i
      | zero =>
        intro x hx
        exfalso
        rw [Metric.mem_sphere, dist_eq_zero.2 (Subsingleton.elim x 0)] at hx
        exact zero_ne_one hx)
    (union' := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_image, Metric.mem_closedBall, Set.mem_univ, iff_true]
      exact ⟨0, x, 0, by simp, rfl⟩)

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_farrell_jones_conjecture_on_whether_certain_assembly_maps_are_isomorphisms.main) := by
  intro hmain
  let ctxH : EquivariantHomologyTheory PUnit :=
    { groups := fun X _ _ _ => (X →₀ ℤ)
      addGroup := fun _ _ _ _ => inferInstance
      map := fun _ _ _ _ _ _ f _ _ => Finsupp.mapDomain f
      map_id := fun _ _ _ _ => by
        funext f
        exact Finsupp.mapDomain_id
      map_comp := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
        ext f x
        simp [Finsupp.mapDomain_comp] }
  let ctx : KTheoryContext PUnit PUnit :=
    { H := ctxH
      K := fun _ => ℤ
      addGroupK := fun _ => inferInstance
      pointIdent := fun _ => ⟨fjPointEquiv⟩ }
  let X := ULift Bool
  let _ : TopologicalSpace X := ⊤
  let _ : IndiscreteTopology X := ⟨rfl⟩
  let _ : MulAction PUnit X :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have hX_cw : Topology.CWComplex (Set.univ : Set X) := mkIndiscreteCW X
  have hX_g : IsGComplex PUnit X :=
    ⟨@Topology.CWComplex.instRelCWComplex _ _ (Set.univ : Set X) hX_cw,
      fun _ => continuous_id, fun _ _ i => ⟨i, Set.image_id _⟩⟩
  have hX_stab : ∀ x : X, VirtuallyCyclic (MulAction.stabilizer PUnit x) := by
    intro x
    refine ⟨⊥, ?_, inferInstance⟩
    refine ⟨⟨1, fun _ => ⟨(0 : ℤ), Subtype.ext (Subtype.ext rfl)⟩⟩⟩
  have hX_fix : ∀ H : Subgroup PUnit, VirtuallyCyclic H → ContractibleSpace {x : X // ∀ h ∈ H, h • x = x} := by
    intro H _
    refine ⟨⟨{
      toFun := ContinuousMap.const _ ()
      invFun := ContinuousMap.const _ ⟨ULift.up true, fun _ _ => rfl⟩
      left_inv := ⟨⟨⟨fun p => if p.1 = 0 then ⟨ULift.up true, fun _ _ => rfl⟩ else p.2,
        continuous_induced_rng.2 continuous_top⟩, fun _ => if_pos rfl, fun _ => if_neg (by simp)⟩⟩
      right_inv := ⟨⟨ContinuousMap.const _ (), fun _ => rfl, fun _ => rfl⟩⟩ }⟩⟩
  have hIso := hmain PUnit PUnit ctx X ⟨hX_g, hX_stab, hX_fix⟩ 0
  have hinj := hIso.1
  have hEq : ctxH.map X PUnit (fun _ => PUnit.unit) ⟨continuous_const, fun _ _ => rfl⟩ 0 (Finsupp.single (ULift.up false) 1) =
      ctxH.map X PUnit (fun _ => PUnit.unit) ⟨continuous_const, fun _ _ => rfl⟩ 0 (Finsupp.single (ULift.up true) 1) := by
    simp [ctxH]
  have hS := hinj hEq
  have hval := congrArg (fun f : X →₀ ℤ => f (ULift.up false)) hS
  simp [Finsupp.single_apply] at hval
  exact Bool.noConfusion (congrArg ULift.down hval)
