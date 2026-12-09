import OMAStatements.S_mo_320756

open CategoryTheory CategoryTheory.Limits

namespace MO320756Proof

private def boolFunctor : Type ⥤ Type where
  obj X := Bool × X
  map f := TypeCat.ofHom fun p => (p.1, f p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

private def boolMonad : Monad Type where
  toFunctor := boolFunctor
  η := {
    app := fun _ => TypeCat.ofHom fun x => (false, x)
    naturality := fun _ _ _ => rfl }
  μ := {
    app := fun _ => TypeCat.ofHom fun p => (xor p.1 p.2.1, p.2.2)
    naturality := fun _ _ _ => rfl }
  assoc := by
    intro X
    ext ⟨b1, b2, b3, x⟩
    cases b1 <;> cases b2 <;> cases b3 <;> rfl
  left_unit := by
    intro X
    ext ⟨b, x⟩
    cases b <;> rfl
  right_unit := by
    intro X
    ext ⟨b, x⟩
    cases b <;> rfl

private lemma kleisli_comp_apply {X Y Z : Kleisli boolMonad}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.of) :
    (f ≫ g).of x = (xor (f.of x).1 (g.of (f.of x).2).1, (g.of (f.of x).2).2) := rfl

private lemma hasEqualizers_kleisli : HasEqualizers (Kleisli boolMonad) := by
  have : ∀ {X Y : Kleisli boolMonad} (f g : X ⟶ Y), HasEqualizer f g := by
    intro X Y f g
    let E : Kleisli boolMonad := Kleisli.mk boolMonad {x : X.of // f.of x = g.of x}
    let ι : E ⟶ X := Kleisli.Hom.mk (TypeCat.ofHom fun e => (false, e.1))
    have hι : ι ≫ f = ι ≫ g := by
      apply Kleisli.hom_ext
      ext e
      change (xor false (f.of e.1).1, (f.of e.1).2) =
        (xor false (g.of e.1).1, (g.of e.1).2)
      rw [e.2]
    refine HasLimit.mk
      { cone := Fork.ofι ι hι
        isLimit := Fork.IsLimit.mk _
          (fun s => Kleisli.Hom.mk (TypeCat.ofHom fun z =>
            ((s.ι.of z).1, ⟨(s.ι.of z).2, by
              have hcond : (s.ι ≫ f).of z = (s.ι ≫ g).of z :=
                congrArg (fun k : s.pt ⟶ Y => k.of z) s.condition
              rw [kleisli_comp_apply, kleisli_comp_apply] at hcond
              have h1 := congrArg Prod.fst hcond
              have h2 := congrArg Prod.snd hcond
              have h1' : (f.of (s.ι.of z).2).1 = (g.of (s.ι.of z).2).1 := by
                cases hb : (s.ι.of z).1 <;> simp [hb] at h1 <;> exact h1
              exact Prod.ext h1' h2⟩)))
          (fun s => by
            apply Kleisli.hom_ext
            ext z
            change (xor (s.ι.of z).1 false, (s.ι.of z).2) = s.ι.of z
            exact Prod.ext (by simp) rfl)
          (fun s m hm => by
            apply Kleisli.hom_ext
            ext z
            have hz : (m ≫ ι).of z = s.ι.of z :=
              congrArg (fun k : s.pt ⟶ X => k.of z) hm
            change (xor (m.of z).1 false, (m.of z).2.1) = s.ι.of z at hz
            have h1 : (m.of z).1 = (s.ι.of z).1 := by
              have := congrArg Prod.fst hz
              simpa using this
            have h2 : (m.of z).2.1 = (s.ι.of z).2 := congrArg Prod.snd hz
            exact Prod.ext h1 (Subtype.ext h2)) }
  exact hasEqualizers_of_hasLimit_parallelPair (Kleisli boolMonad)

private def termAlg : boolMonad.Algebra where
  A := PUnit
  a := TypeCat.ofHom fun _ => PUnit.unit
  unit := by ext x
  assoc := by ext x

private lemma not_equiv_kleisli_algebra : IsEmpty (Kleisli boolMonad ≌ boolMonad.Algebra) := by
  refine ⟨fun e => ?_⟩
  let P : Kleisli boolMonad := Kleisli.mk boolMonad PUnit
  let X : Kleisli boolMonad := e.inverse.obj termAlg
  have huniq : ∀ h1 h2 : P ⟶ X, h1 = h2 := by
    intro h1 h2
    have hfun : e.functor.map h1 ≫ e.counit.app termAlg =
        e.functor.map h2 ≫ e.counit.app termAlg := by
      ext u
      exact Subsingleton.elim (α := PUnit) _ _
    have hcancel : e.functor.map h1 = e.functor.map h2 :=
      (cancel_mono (e.counit.app termAlg)).mp hfun
    exact e.functor.map_injective hcancel
  have hex : Nonempty (P ⟶ X) := by
    let g : e.functor.obj P ⟶ termAlg :=
      { f := TypeCat.ofHom fun _ => PUnit.unit
        h := by ext u; rfl }
    exact ⟨e.unit.app P ≫ e.inverse.map g⟩
  rcases hex with ⟨h⟩
  let h' : P ⟶ X := Kleisli.Hom.mk (TypeCat.ofHom fun u => (!(h.of u).1, (h.of u).2))
  have heq : h = h' := huniq h h'
  have hfst : (h.of PUnit.unit).1 = !(h.of PUnit.unit).1 :=
    congrArg (fun k : P ⟶ X => (k.of PUnit.unit).1) heq
  cases hb : (h.of PUnit.unit).1 <;> simp [hb] at hfst

end MO320756Proof

theorem OMA.solution : type_of% @OMA.S_mo_320756.main :=
  ⟨Type, inferInstance, MO320756Proof.boolMonad,
    MO320756Proof.hasEqualizers_kleisli, MO320756Proof.not_equiv_kleisli_algebra⟩
