import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1

-- Step RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H3.R1.H2
-- Credit: @h1neolzr7f

/-! Kernel-checked linear resolution refutation reusing the Apache-2.0 resolution checker
from RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2. -/

namespace OMA.R45L

private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b
private def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)
private def symEdge (mask i j : Nat) : Bool :=
  if i < j then edgeBit mask i j else edgeBit mask j i
private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hkp : 1 ≤ k := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']
private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none
private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym
private inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
private def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
private def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
private def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
private def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩
private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _
private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩
private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []
private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h
private def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs
private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)
private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs
private inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
private def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
private def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f
private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h
private def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => false
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => false
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => false
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => false
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => runSteps bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, cf, ht, h => by
    unfold runSteps at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a (p, n) := runChain_sound ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv

private def checkCNF (depth tokBits tokMask perChunkM1 steps chainFuel m : Nat)
    (cs : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask m cs) with
  | none => false
  | some t => runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel

private theorem refute_of_checkCNF {L1 L2 : List (Nat × Nat)} {a : Nat → Bool}
    (h1 : ∀ cl ∈ L1, cl.1 &&& cl.2 = 0 ∧
      ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (h2 : ∀ cl ∈ L2, cl.1 &&& cl.2 = 0 ∧
      ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (depth tokBits tokMask perChunkM1 steps chainFuel m : Nat) (chunks : List Nat)
    (hc : checkCNF depth tokBits tokMask perChunkM1 steps chainFuel m (L1 ++ L2) chunks = true) :
    False := by
  have hall : ∀ cl ∈ filterMask m (L1 ++ L2), validCl a cl := by
    intro cl hcl
    rcases List.mem_append.mp (mem_filterMask hcl) with h | h
    · exact h1 cl h
    · exact h2 cl h
  unfold checkCNF at hc
  cases hload : loadTree depth (filterMask m (L1 ++ L2)) with
  | none => rw [hload] at hc; cases hc
  | some t =>
    rw [hload] at hc
    exact runSteps_sound steps t _ chainFuel (loadTree_all hall hload) hc

private def tok_0 : List Nat := [
0x3a62fc1101604a87a2f8008bca0dc8bf47e71762f8ca50a2bcc60ef1e0a1a2f00053cde05e81a50c35c77b7b3182b62f8005211762e8001ee3d94345e000a0dc88c9194fd1f9b6f02c05cac9e60340b90a45d000f420dbd0,
0x5107b46783042b1840037952c0680d8c218685dbf21550e2b81803715a7a230000506e462ebf47e71806528515c2bcc60ef724a1dfe8c47f8dcc0c0193d71740029e6f03005e81a8be63077a96542312300001582b5429e8,
0x580b9593d206c1721a8c6000578ab31866002c62000a414f37817a069433941de1b837c112e26320785915a779e58198c00007b8f6724ff5fe4608c2765b981b18430dbf21542e2b8180443dadf800018032bf4f58ae,
0x19f186319d06de06860c5f1de6322f80002c05e319593d20c231800724ff5fe4613b27700d83042b1840029053cde06081a8be63077a9650e31e300008bd1823128519433067a8672904607c633a0dbc0d0ef3a663054c5e,
0x87717c002230b41a11722e00065c7c00152e62479297000e454829e7e81b8378c07e6a11bc0a8034e55153cc1ca84dbd84d15af2ccb8590025c62f00032c029fd1976fce45fa3f38bd176312858be3305f2908ba002300ca,
0x1e51900039150afd03706f7e718ccb8a615f181cb0c48c6000018040025c42cbcb02e078e814c03718c0045e87d0f54b8a68be885170ae15f180790c4184e59c2060030f114b800536dd06e01972cf2c3e460000fd21cbf3,
0xa5c7bb91506fd1f9c601943263201703c740e921405ca5c002fd3cc068172148c80000b81e3a05300dc63000a414f0bd8c0001ca28982303d4b8ca19318e1f43d8be8ba320a615c2be302b1184a5c001970023e0c4a9a,
0x11794829e6f03000d2844b22a2340a632e00c0200131918c561e63d20b9480008cadede58e510ae563400014829633467000fd1c8bf57f2fe1fc0008cabf40d1d33ce094101e8154630cc00600a58a3300002e078e9c65,
0x3c0697ec5d0006540580c7e30de2ebf87e719d4ba9087d0f62fa218bc298cb803008004c6463158bf4f31e905ca5c004655fa7980d02e66e7a03c065158c6e2f00050674230290520000650c98c805c0f1d03a4850171d0,
0x3b63bc1e2f35e60022f4168b10562bc6381f15228a27448ff4398747f8731149db3d40a4588a13dcc0cf6997046034020012991780041182518c00394512a1a088fa1ae36207b034260f0149db8bc0017e817032734e6800,
0x85c7c1e5c4a8bce5113c1689305623c6331d03c819dd72a0a442881398bcc004110f616607a2d3bb0c21945e000659fd43f8bc05c0caf382d1620ac578c703e2a1db8a3109124415e6001ca28950d0446b8d81f503d101fc,
0x1522059e469000e514341180703e0146903276e213fc882ffe348007961ec3e4691528a9128a37fa7adfe4690007d1c18a31b4e56348003bc76c54c4244b10634000786f4477c64000bcc4e89e32e00c020012986240b017,
0x2be0ba3580088710512b320c71a8002f38d22744f0a414a65c018015e8f24c481602f0b9e5c5e1028a43205c45abcc001967f50fe34c168b10562bc6381f15228a247fb105fe4433b67aa22819147119e5b7f1c037d43b95,
0x8dc002213fc882e49ffc038051b40046c8d606636c4688b10e35441634894e2b320d41811446c00095143a156e6318622597261d2368008d67ac50c6b001109fe4414a8ffe01c028d8000cb8030080040514c318058099f0,
0x8de000f58a132e00c02001014624c601300e578b282e8d80023589d32e00c020012986300b017026030f815e05d1ac001967f50fe3646d8d60663744688b10e35441634894e2b320d41811446b000a1db98e0188a81450cb,
0x87f1b6360198e11c6234458871aa20b1a44a7159906b0bc180312534a29486f46c000a1c820e1318a2000c6232f1c40046f88d11621c6a882c69129c56641ac2f0600c494d2ba591bd1c00025450edcd0a8c418c95d2c874,
0x82718e07c700330c9e59eb14265c01804002530c498c02d0b8039f0860638170290207b458bce0b821516c6b000bcc4f8a082715631c0f8a914635c6c13a290cb8030080057a18931805c0980c00e578b282e5e6000cb3fa,
0x19ca72360008d71b0f59ec032110ed89f8ab1ba2a4468a311635443635105129c56641a8302288d6000518a132e004c498c00e410c72875183f6360008d704628c0f8a915544a863b635c6c0fa032881818298d6001ca09f,
0x664c682f8600c41ad29a514a43791a8007967ac318a146a65c3506b1f6e55158cb1b62ad51a350011c00cc323d6284cb803008004a6189318059f5c2e00efb6181657dc0a5f7bf08d83ed0f3855383a63600050e8554b106,
0x47f1b0000821028aa358000f61f115469000659fd43f8da8d4500a28d265c01804002530c481602f0b8f83cb3d60b8519ed8bc2c514a274481d11a8008d71a44fc138ab18e07c548a31b238c4688b10e20a2538a8d40cc6a,
0x13c65c01804002530c481602efae173cb6171b05045e72905a0ac6381e7759dc327db0c1f73ef7e0a3e371cb1021d5ca9c52060d5e62350001fc382538dc000660be51ea3c0018c02601cb282e61a2c635aeb5da1ac4207f,
0x6171b17980032cfea1fc6d5e605c0cbed1a63494609f14676cf60445e6001f689f72876e08c0f7da000e782f3b71562a4518df11868c4572b10e35441634714353ed000f2cf58a314265c01804002626362f3000bcd1a89d,
0x1ba95c3a2593983a01e21a52e0006d0e56fe8d4002978ba7340da355e6280511970060100094c3120580bc2e796c2c51c5e7290586941572b18c4288181e731e49dd0522a4f71cd000bcc4e89e32e00c020012986240bbcb,
0x32134e79cf000e4943a8613304e2aa888c637607c548a295c398744b23a10aa1a52e0ed4b800132270f545e00035c6c2207e000142a8d1a2fbc003ed43486471bee0003e88119e7da00143a881c83750caf3000e4943a88,
0x38c2cac8048ea0022ac578e8000e2b320bccc8001cb6d421239800724a1c70a8812e2644e4158af18e07c5e3df1501e03b8a289c3a0733991c80028d73036d2c8840ba5be38000823049ca4138de0000b81939d1a800017,
0x3aa20720dd6c695c3a87439812c261e18c2000e699611cfe9443fc1ba95c398746c8964730e86fea810a8198c206c0e9da8c200208c128df04e0ac1682a0007d90733d1dc0037f6e631e3b0001a23686da134260000f01a,
0x8f600237c781022083981d02c8ad1425712c378f0259090170421b48f4000740de42a8681e4790011bc3a9ba3941923c0003767303246f000658cabfa7e2029f999715adf9bdb910dae54668e5540df8002878c2a5c4c818,
0x45095c4b0de1ba328f02590b0210d882e0828463e8008f80602604b3c31f0004794b21d03ba28456258421c8052108f047c0011e80c47b1022083987545695c6f2590b8211b29c81c60a1b19b402d1e8001cc3961dc4222b,
0x3b22380da888f63303b2a072a37e3d000729184500ac7f0a21bf47c8f4f2c0b8198fa06c0ec7e0ec1cc3aa284ae71c4b0de1ba328f0211083184003643986ec3a0770c48a12b89679200c7f95031000a3f0008f61d839a2b,
0x8f076de58a002efe0ce3f11eefccfcc7a00025c4ca278fe000398743991f4002888f6414660be0ec1cc3a99e72a8a1fd0df1a440c4b3fc6fe650ef1e06e605c503f8338fc4053f330e7e47982e3f71f0001cd32cfe9fe1db,
0x6fe3806fa8772a1d99e0ad15265cf80030080040b14c6fc000472881c2a1c503f86fcdf80047d8f4065e5c7c72a32c6faa06ff1fdfe2887f4414cf47a0001d8429cc8f80023d47f510384828cc17ca1ccf47c7f406c0ebfc,
0x606a2a23c4e89313625c800011f04b8998fe76c3a03c07e081149d51211f0002881c24145f28733cfe9fe1db6e67705004c084095fc19c016fc47b9947e67edc88021e61b4b2bcc09b1f0001cd32cfe9fe37e3b60600c829
]
private def tok_1 : List Nat := [
0x8e40023ea578c2a20562871b8311b22078d6065e5c6100037865259440a803b8e572b1840046182d1623d37e8f80600c8298e52044b8991387bdbf000510414cf3fa7f8dfc6fb950ec1b6400a0338e447bc81000cf04b227,
0x1cc95d5037f0e83340ca8a3762503022c9040023e3648e40600cc7946a965ca87790200219a048e51c8000760e68a12b8931baa1e3e0003770c21747202f1e80d81d2a050c00c720011e4e5a590c51e8003cb6fe19064259,
0x90605c26c841242bcca99701520c002871a6410703914a4245550c640a7e0260f03d463047484000bf5bf81b1c07ad438951588a6418001be32d50482000e5230c815102b143c820e71ad2bbcb1883700ca078c2001b20dc,
0x5111f23f4817f8081fd19e00d1e80c0198f272de5a5910821515c7a0010ccddc308f50b80d9438f40023d81803607637c7e8fc000cb3fa7f9186413950ec1b43b9cc908249438e11c120dbf8198c2000cab911ef21000288,
0x12424cce0f7722a0c368de4569703cb7e0002644b89c452242408188fd0ccddc2e86120c001ea3de0f240800036074261500060100095334050c09c0402e642030af3e11f80047f510385438921268a11086d8f8001ca099,
0x3da81026025084854a194a1c63cd0cc7c0011e9bfc61030854740e343d184002048c231c502878c2001fe03b7f467883a1e43237a3d000602dfd0200a1906710f1078c2001bf4348c31ea3e4070e61d23ec8351038482a87,
0x300dfc368df72aa5c002881c24146628733cfe8053fc2aa671070a012409cedc61000e504ca888c320d809ed8f8028260252aaa5c138a029a67009a97000ff01dbfa5e6678501076c68643a86c0ae3791196f4b221241800,
0x38f2caca1e0083ed8099e33a0ec1f013122284ef8182ca048ad8272ac02df8c3779917c408854f0df8003927faa5e28c548ab15d4345852e001bf01e0340722e95900601000a978c31fc4b89c0e61d0ce9a07f4028073fc,
0xf62152bae10cd214003f08af1462a4555131f0ed8197971a43d8a972ae0c6d48300024c4a4693eaa2c4b0db634e5433c7c000e512bc7d44cf183d0790cc965128fe1405f80980c33915c003ef51b0f06d0db1a28800f01a,
0x10b224003fd7ff220003f090d1462a4555131f04b4873bcf2c0cc86000fea1fc6d8da0023487b152e55c18da90e0012bc7d7fe899fe0790ccfe8cf17b027218004439060780d01c796c04acc3f8ef1050f2261b036c7f395,
0x1b62f1451fe1262a4211e090c001809ed87e1302144138a898422591b036d0d28d1d120c003f08f91b4cb48613225d44c7c00120e44c518a915544c7c90e76de58198f8001ca2571591f5128780c0d90e61b81b4065cabcb,
0x6c881d2c8c49121cc3b0584506c8211dc1262514748a000f19131b81f41e84206431071401004036074a848900095e434410e61d21fb64376964cb19e1b41805e013514a34ff09621c108bf3430cd218002260f41e52ca25,
0x9163614589412b2040d81d918674d00fa91a000010042a12300028990e24c4a3cb51605c268db178e5546a8c3fc7e0370671d031c618424a2e44bc3f6122fc5fabae7e620da622c0b41e0e248b00120c0b81909b2186b8d8,
0x3403ea4700090e2504bb1a51619c6db9591c001ca099158238cb1cd87f10512c8d030064f58ae12265cca80a91a000dc0600c695c6b8d81f481d908c4128a3a468009151462a45591a06414bcb60321d44b031f5228001db,
0x2ca52c8610a51b2400028a1b4345b22838d62824780090c35c6c3644b32398f8730ec160d94860002043205c3592380044391523628c548ab2380c0193d4f2c58c87516a246c48a00076e472891b0a2c589ea0360764619d,
0x3572480025c9201f4378d118488d4621f124130f0c920001d03b8583652440025c4a41be48000916a24ef096916001ca09933c01809c86030065e5c901ae361b22591022082e22b3645a8334860008692bc8f89912e24c47,
0xfbe380a08d71c0004439071e80037e8f5215bf0008f922a2146d0400f01f99690d1462a45592425c4e48133a0600d81d9191f00019e00c04e490197961f03d8592d48ac3449200122c6b8d840e3124949163f2382c864,
0x88676e2089487e7d4cb0968f40023e01e0340722ebcb2b200c020018f51443d8598a9155bf097138a24d019d1f4df80037e4561a16802004a7b5bf000728265bf47a0400f01fc708ee8646c3ed4b2594320850b8060d647a,
0x4a40e82f1c58f8000cb19e78c41409c7d7dea35cc0a01b484d810398f68a115096100e28e38416040003b0773991ec002248fa89e3d0180331ede588172a40d09bcc06b10d80c4187f1e80047a8da6584b1de3ea2523d000,
0xbe9d5290d06b8000688df1969ddae332036d70003951b634481a137980e8e28620bc94a428008f920c6b8d81f5225b50816421e512a5c140384698e05511f0003935141e468a255062824180072a8a06d8d120684c3d3cc,
0x5a0b4c34b5c00073040869796c680b8966b835c6c0fa712251bb0c44b81e42f97f4a43d9ae00090cd703ca254b8280708d31c0aa1ae0001b62f07f28d79cb84708e812806cfea003c01064300072e251ae28d1c23312e080,
0x7980d621b0238b0fe20b0200073040c6b104e54500db1a237d5425c1c31f00035c8da67882bef51a28081a1306af323db1f8df1adae000886c0a1fc4144c6e23e4856b81903085d108f2ce28170360764618801a038ad001,
0x140fbc709054b86706c0db1ed20e3d39112612d99332000f2c26c7a1b6345cba520bc7152304c12a7723e00051a38482a8c140670058f661ee442605e38b1e80039579840dae0008f4d700c0197971f042b9545640d09884,
0x4ea9487d85e2fa5cc070092ca0240039551a1c870905518281c899c1ef1f00044187e6798090509aa35ae0db1a21dc36a528f4001e32264486e1990640c5225e59c548d20c2684c8f47706d8d1128245423320011f031a25,
0x30cc80007f0b6714b783a102d7199000604026368200780fccf35c20afbd46b981b6345994910da94981000448c7c50085102895290791001c8e39cb03acc8004438f4f19132246640600c82938a1ac4207f8f836c688cb,
0x33c674828137dea34a38a11223446f8cb3be82c138090011ea3683e33cd70828851021b5468da1b63453c47c00110d80c4187f1e800226448cca3683e33cd70828857de7285008044acc800301014555991ca0c8210dc1c5,
0x796c680c84d370d702f86a90891848b0200082ce63028de2140c01972a7ac6d8d11962c448a9f416001e581937017c3148448c245810008d6f2d8d0190d26e242a0b000c080f01a038f2cac8030080063e3320120801fc6d,
0x416c0a369968fe2644b89c0e88a4ce890008cca3e8200780fcea8090000780d01c2b2cc8004438f51040cc3f32d1784e01b03a676463020008904c8ac11d174cb22539b1b505b020c66e00c0193d62b84899732a02905800,
0x604001f82891262a6341f5030064581eb604001ca09813f175fc19591afc47b00a44cfcdc8997416a5ce28180986e0f405f15a895058000d62103f97d4b23f94b8007e115d0580052f00e2340288b221bf4588e915228809,
0x32f15c001ed084130129eb13628c583f832aa2df88f61b02f1f99fb8ae0018137e512fc06c01c6648787db020002a84b8ab44aa2c3e07d0de3f8cc013018609bf00044c1f4342256040780d01c6647b4e00fb0828650f0d8,
0x32188d7a040e25d4c38f36fc000cb09813426cce8046647d00c01b03b23181000886f1a1fa0b8a31522ab028aedf9448d81f4a2c581ea3400600d81d91882c002260fa8962b81903c76c4909351235c7d3833322685680a,
0xb12455039153e6b0210c7160178321dc50e93449c680007b5bf84c190854f58cf1842c14fc570011f63da576fc2bc572871888100c0193d6df8002881ba3286f2876f2a811025915a06c728583ce7a12d0b005c7ace4017
]
private def tok_2 : List Nat := [
0x32edfa2b8af11c2b943c628d08100c0193d6df8000c4186a0e340005111a00c0190531e50abcb3db15d2c8e30c80943a0584d86c4d78708ae0010245702e1363401b3b2de61a0ca8e495c39c680011e50aa5919e3083b874,
0x7e6e44fc86c03661e3900d8aedf80009f12476e3d00013026cf5472001208cba5a15a17cf397516000984457000f2dbfc6f1be2092d37e000dfa2344588682e20a0b000e49430988aa27e2e9958a8fe00580c7e202a28bf3,
0x14689cf50ab154074f9c7111f1f0003f832a031f880a1eefcccb88f8c5180e8457000a20709051982f943b7e03c069994616fc0023ec7b6fc0600cc723d7208518b04b06706f0f753edf80037e02f1e9fc19c016fc4050f7,
0x371f04f8a33d4de4003f832b21005bf10143dc3686c7e665d2d0ad0bedecf417505c094011fb1bca7c581eb6100647f9bb30e1ce3e0006fd1f22eb321302684dc7f0060100087431e8a44837e0011f63dc7f9049622b89f,
0x3d50d00d81d8671f0018015e451047c2e6770c03a9bb3b6000cb95011f0ba3143044e6ec39c7c00115ccaa830151c4cb88f8c2001440e11982f943b7903c069994616f2001bc8981351c99e0180e6779138936f200241379,
0x1be7143906b0fe2112d17d0f2038c3b79000e49feb7e6f276e2eb321302684dc7f0060100087431e8a4481db00076c4c09a8fecf0399db00076c560af32e028ca8a38f47a80c1db000a1c820e01a6dfc0b8198c227c519db,
0x6f2000b014c02e82c000a613a231fc195018fc5f9c653d119cab82e3cc76c000096050fe36a0b8b11d22a4513b711a22c438828904c09f7f06564200b018fc4050f77e665dbc88e8af18941809000a15130e1198de14f01b,
0x1b036d2ba8a0c029516445000e480c01b03a6e24637e30618cc2013018671c900038adf8dc0192c0008b906b0d48adc90000bc189113914b2294688d8514df80045d3b665c0180400282c0c01b03a6e0a79da85d0d218433,
0x722000630c2516e445286f8d0955c8800728951c9445140e480001e03455e2300088c0600d81d37055ca7c8c88b0b8c1c308d619031c338de8b21a1cf11b114001c588a6e00cbcb2c11ac013642e43683539588c00031259,
0x361f03dc692f6e5515813018670490a28af21c6d0db1a2a25142205161e846c9039e400b019f008b78002154aa39d458a55123108029a33e41a2b8000d019d15c45000e45020197961f03da5572a39c6b28b50a2946ea89,
0x52e000308604b28b07f09379c7802646d000df86f0fa4b219030b2172400141a8a1a2df80037e370065e5b9214829630a9710800c052593343f94b80045688c3946100123df80fa052c0dc900088ce4a28c548ab1156f17a,
0x1ae3e92cb648d6f2d908190c26e1bf0004aea2a478db7969640c861370df8003ef52e079993cb006029bf0a414a6687f25950821468b9552e001bf1991f4df80029738a0600d81d371231c90a414b1b52b8de1f4964c4064,
0x8daa5c0028e7243750cb920011f06c2578da8b03c3c96c83f23e0004b2a3a36a571ae311b22078d6065e5c7c0001843d1b8456060419c58da001bf01e038cc9e59f01f6e486c0db514df80025943c190149b8724001bf0d8,
0x4465e08109d01467dbf0006b28100c01942af2dc887c0f61663489d72a24a2b97e2d4015ac8001889564807d184e610a8ca036d65ac8007289514b8a013adf8520a58f80780e33279600c020011f71ae383921b03f92bb26,
0xf71a5ca8931ce8540c01d3bc7759909d11800c0080a31adf8003cb032079023833bc320630934e68553d0cd03ae5546a8c0dc20c72222704275bf00051629544b596fc1ed15a280f4d64003cb032810622550fa1bdcc32a,
0x6fc3606da8972a2905287b796c680c81e9167d54b80051623452a891ae3e9bf3cb0f6165cac641fa058c7001664c15c18a66fc0000f383440298e799f12a010d037e000d65bf2891bc31546a041ce0610ab5900029052b7e,
0x6f2000ab81b42b1e4fa16050a26c7c9956fc001e597a0321a102398488320634794f41302f1b96f20006f0dc7309543eb59000e512a0988bade4cabf10143d9f999750879cf408c178095b7ade000b794bc5188b1522ab59,
0x1369621f1950f50f5f8c3744517dbf0004087786309342a8b00d84c0c86d8dc868722001e581909a810640c642a9e80e84c3d0fcdf8b1d0dc178381bc6fc002233833ead6544b790f81ec2cb7e02e064269ac3bc19049a2c,
0x3e85804d8043b665dc880079605c0c84d3f07f8640c60847a1f9bf132ac744d86e3e8eb80e8706cedf8003796fc079993cb0060040507c0f6164cd19c02004cb8b79000e0cfab59512df83e07b7220610ac793e839dcc285,
0x79655c3201b42a580e58020084283a9755bc0014b8a814e279fc2de8a31522aa8b6f23606d8bc4d0cca230030143f8cd297000e0cfa8d96fc1f03d8594d0399c93911fc3f0cd3f11ecfcdbe26800005c26b50724000ab81b,
0x37678618434866b78000e71d0a35bc8004b21dc3a2575bcb78000a814e2784c3f832a76ccbbf100601000bf341679cf404c3b600115b95450210520a55bc065020c451c28049a843c11a86108c42a074261df3ce0e96f000,
0x6f23606da5772aa2a3e8740e61b4520a56c88885028c4583983c860476d0cdd891098065c59db0009643b87472a8a12b8da1a2295b2284140a3a358c479681c0cb7e000b79bca1503006d0215729e316172578fa1cc2684c,
0x70688146a0714c0600c82943eb78b01f27de0080210a1226496f0000f81f437b2a7305e003102016639c90000ee1d11437e000f2cab87c0f606d15b95450854b007a1ac0108525c4a4370363836462996f00072876d6f37e,
0x4d076c0020418c8562b81b0981a03394f37d0ba184570011156f3798ae361448a414b21cfabcb63522c0cade0008540c01b03a810ab94f18a05e1728914877a1a4338606dcd50578ae0014588d14aa25bf3924b83706e8c4,
0x4d0001b29c81ac0f14222014037147297000191340186ca72c6b46b508281340003761d6359ba1262800e8343c0720f38424d000221a978830fe231db8a31522aade15029c4f28b3eae45fc04d03277a1a4338ae3606d8bc,
0x3641756f0000c21e9158857965e80c865376a5c000770e81612ba6815029c4f0987f0a10cac3e7e30de1ebf38be79c1003c35e9a00022b72a8a0424091482960426879605c0ca9703607646188809018e3c910d81d41a9b0,
0x87af60e60d90788656f0000ca204bd43d000d950d06a0785e8e60817220012ca684a8b78540a713c261fc28432b0f9f8c3787afce2f9e73d088c1e04c0f4210e4268000a5d2b8d77e0d901003c07eb78428692f4b780022b,
0x61cc3c2433700002c8410d2925f400c570011ece522802c0d0520a53cef384e90d64600c020012990f8002570e71f5b20200780fd0d01803a130dda193c218071396126754f888c7220012a2de1b036d2bb95514291c881d,
0x8f10f914062148294c41011fec25e38000780fc261c73c22003639612628110c7c000730e507587c001b2a1f0fe21035c3e0400f01f9c706915de606d0eccdc523c72023fcbe804002531e380066ef24500ff5c452c06006,
0x11865c01804002531340006f2b79c88de18ae6146bc70e81ce3e8660f2d901003c07e371cb0a0608f24530a43aa7c44681d068889b28720d8f322bade0003fc8430479829436a22608001e381803607503b539183723e47b,
0x7ecc446a8b6f236dc88c56b2dd10f8185bc00144a1a148060ef391000b79bc8db608a2462b596e887c0c2de000290529f56080011028b19a36852a745123716f0007289a16f0a814e2784c3f832afc5f99e73d0080261d3,
0x4501ce3e0a6906058f802805c709e38007866cc008f10fe5f641800792cc07f9087ca639f1c7c0007d5e70a62023c4f999f02c00c0214c78e0011028b1b82352e392724000bd07b8d21f02cb952f604c0619c124b781003c
]
private def tok_3 : List Nat := [
0xa24520a5516de50d39109824d1607d456d0c3b3c7000c1144b7e724de46f0c5730a343e85a1d2f1c0c01b03a81dba48c5c27046e1010d8e58d009212a889c900070887c6e0c94c2fa9e388d12afa5ba3e7032f2dc687b,
0x2f6e48000d86b2d64004455bce481003c07f245e3be9516de46f0c5730a343e85a4591f052093706dd00cbcb0f6f30d91080e6f256f0003aa230f881d06887df52287981ce2b9b00d91f00006d0ec6c1f500011a294eabe9,
0xd88b1c88de1b8325cc25a0d0168d92610e6f24018ff2105f4a58f14d0001448933bce440c0e71d07d12c3981361991f9cd118e4400359724074262193d0364713f34aafc43e06f63ad64001f443426c741957300303e868,
0xf421068b3a2de29052c6b54c281c9000728a2c3d87c0b311452a2b2d4ce98187a200971c88005bd1562a4514b295c3d085456d640028b5122956f0004d11462a4555bc2a05389e5167d5c1bf80400f01fb599228883786e,
0x1b03792a28d0f61f02cc4578e3a5e616a70a02c0989d338e480021978ee512a4701b62f06c90772aa28ff0851022901028164e7283fc700001ec3e05988ae54b50db20c955e38006b2e462ac548a29512c8d710a17115b95,
0xe512b8740e6e4436bc71d2e04520a548428116079730c9c83c70000a29468a414a3912128c140f1c0022b72af303c8660164351517e14004cce391000d65c8c558a91452c8850b81d1159c71081d4b7b59000e49bcc70,
0xe49acc701bce623e39490871c3a079722728368207d2889160a06b20002b87f0ea5be420000f61f02cc457985a8058132d26703609d67f1f0002198e11443d87c0b31162a3cc5a05aa2a80b04004d4499c14a274f9c70,
0x4d1019340003400119919f14c7d00c01b03b231ac8003df12c0c01b03b126464473409a0001db7f8fe93401e0340722eb320760f9e5803008005ac8a814e2604db948ea63c3d87c0b2060461f33e0774100933588b0321db,
0x370623d840f1ac0cbcb8e00003a0784a8d906d392000df92a39110af2d8d0190d26edb20611ae95dc880072a8a1150da0f0d91c8800728b7945c0b89c29458c0a89ad6602268451020374064427bc4e81d3dcb7800407,
0x3300323e0000060057a485000d91e48031fe420cb98713a15c362308f8001140600e71f4dd8290300650b02007e756380005bd154560998a917628a5972229052a8e8e095c30c7c10af2d8d0190d26ed6f00072a8a9c947c,
0x4ae3612a0770ec1b63e0a414af252100313a65e3e00044227448997006010009a0320404061808f8001caa2a1b63a473a548e029052c7c0c01cde49bb0060600c9977162ba380004af1f23587e79605e4299730c27480995,
0x6a31cb1971b6e484ea544841b5c88008d61958d487000d91e490900665c4ebf832b19df8bf390c001c8c8689c36062c4d4a81da3db641b8e58303530320a581c4b88f125c880051436c748e74a8abc368b112288a43000,
0xdc19de5b1a2f005c4e097018fc544b594429346c0de202fd84e8832fcfd52587d7e6959f5057724001caa2814a25c553048d28a9e586f0fa135e600b21a608cc013724001ca0ac11c2662e9cd8e11f1c88a414b21de4c86,
0x1382ba44aa232f1a6433cb122065ba3740009a1acc044d000057aa232e00c0200190c249ba1cd03006446a16298058101f3912000caa9e1f1218002564aa1f63e00043e81c0c470000e480f45d79625c3da28724001c907b,
0x32a031f8998318fcc028063cf194e982004a589ba0005bce4628c548aae4a4545d6e81ec33b1a5bc0004e0975129a22744d914001ca8db1d239dba0a412e2a98238390f1a5e4bcb210135e6374000a26270c589b1c064a68,
0x3e8a251081803a360628dc0de811cb03c15e7b91080032a031f8bf372319c46197544e483d867634e44002581bc3712da5a0fae48000e919aa8a432a2000a25108d818a3706486f0dc969cb0e91cf225c88007291fc5608e,
0x516e0e45195018fc5f9b918ce230cb803014f24398780ca5ed108005131386c0de1b91363e2680e62b9e4997006e4400098158238ca80c7e2660c63f300c014f3c653a6080129626e8001ba4518a915545b833eae444e097,
0x2744f1975bc0116f0001021a58d391000d711583f09a12c424432c071620c3f5bc000caa841ee884001db5bc2a05389e7f08840e45d6642644e09700601000a8b8eaa24c78181b0314462043e67b81e1db000885ba394,
0x450e54520a5196e5d472a35bc389c4ade0000740b14c8f8001cba8e106384b7b980bb10c003f832a8840580c7e23dc468a57e6a41ca00044e29052b046788a5c8ade7f065510bf11eefcd429e81bc30474025098108feb92,
0x4f5218003f832afc47bbf350a378663938c0de0520a511806cf41e732e09401804002531bc0007282744f0a032e00c020018f8b79c8bc988629046b9339a63205891209028d0396519022020cb80ca44e38be100e616f000,
0xfccec4737800089d1439413cde0003925bcde04e89e14065dbc8030080063e48a148295e4b918d6d71e581709a530f201b5bc001143937223606f0c5730a346fc869127c0f884d91400021029078816448003991ec42884,
0x1eefcd48290000de1c8b92148295e4a21006274cbb7800089dc98ac11ce52059cd13b0284899781000c020013411f0c64040260308240672c71c40071302e48003781482945522151c2744f10432e8a801804002f263e18c,
0x544001fc195018fc47bbf36f719c4608e32ecf001804002a89c8c7c4b0cec6e07e72ca88002277262b04740b1bc736054085202744f09132e00c020013411f0c64042090194639638e348400714a6e48003f832a02c063f1,
0x31824409904340e58038790c05d8e68004548ac3cb780007ba03404340244e69dd11a0a4f9ade000fe0caa217e23dc46bf3507180e81d0000b79bc3921482a95109d13c65c01804002f263e3918d68a9e587e02ecee4288e,
0x89c3606f0c589aa154826815c65d108030080063e221000a40472900007b9344891627cd108003a029052a2172e2744f07a32e00de4b9190e8ac551d00007404e89e32e00c020018f8b785048739a234474436f0740001cd,
0x13c65c01bc972321d158a00f48a5108007f0655f88f77e6a14f41e71bc304210253f68840022113a278cb8030080063e2de14121ce688d11ca403c8607306ec828195dabf4f802e39a001cb22c1c21e9cc2900006547ba83,
0x3a0a146f10517ca10ce08d7e2fcdb7817796c344088504a731108001ee348ce28d20a740002a280e740e68a414a884552de13a278cbc87006f24e68007f0654063f17e719c4608e32e8a59e00a0e81e03297b5bc0011089d,
0x13074142ade20a79cce3f37e2a8800229608cf16f0f73a06704d90500c04cfa39803006c0e8840bb230b8328104e48002851bc4145f19c7e2fccf40250847ed6f00050834ce828e13026c499f43bc0615100044ee4c4c228,
0xba200781c82e006c0ec8c544001fc2a2442b79b7a857307403d0a81308a51080020a378ce2831eedbc002de11a2a0e828520a3305f19c7e2fcdb781761a7981282e418b780028472e3dc3d19c7304156f00014829551392,
0x1021a59097a4e63e9b78003967300c01b03a130259bb91877d8785f12204d94b6f000f25ec0031fe67d6f00072edf95146d52eff1fd2a200089dc9a2814102c4188551d029e5b21496384820dc1890200b819808e60fbc06,
0x71a0740203f090585ca00000a038c7392000de0c886d00a5edb780044ee4d140a081702a043211c24146628c72c37c818d26de21525b2a100c840039851a37c659031a4dbc4285d796c840bc0465f019908004a41c836b6f,
0xf21e0693cf39873c21480544001bf46d52eff1fd2970009492e0710c08e2300006f0e59460790f01806932a3762140c2523961ca21800730a343d0660f237c818d24a49708217e6de280493922f71f43606d39eced91b5c
]
private def tok_4 : List Nat := [
0x10a8ac3d084390a880028e1c2381cc28d10832c81b218d6f2dca35c45413440389750389908000ee1a4bd2737f4369fe38a71271426394000f25ec1cb0063880eb8760c12d9080054423590b941c2416218a0124a5d2e460,
0x10a9e9908006428b1cb08d208370c88011e067e0210180c5f83486a4cc7202d81d790c840008049620431c863772240c01960671ce5a1671a4043906b07e120bcb0e018c84002a2148295cbb21140249821de03006414bcb,
0x3aa0fdca0006de384828be1bce583c87879e730260250847f5b7800730a343307919640c6922c72c234821912fc005f18f06de67d30404202f9a033707cadbc002277268a05040b1bc36062c0a730a36040df206c85bf083,
0x31f14b80064301d4bb6f1402491488d724384828cc1bca286f8db7281983ca748fa73d86b8108473c0022b654f3c409cc39e109c0b94000e61468660f237c659031b6e523ea742085f8bdb92724000e7b8d09809421216,
0x1c2379460df2063486da510e2a5d908827969fc268726b8a5c0039851a2006f8cb20636d4bb21104f2c26b5c0d21d939b37000f25ec003646c89e406303a058dd9cb0320a43921643a0fc1a337642000e6340104c8801804,
0x4a217c38b6f1049fd9508466e001e49bb006061919cb106dbc0039851a2102e8df20636d90a2a100c8c01804002f258496d1044053fb370001dc42a7a642001148a0458a5c3c878730d0ce60be1bc130128423faa5c00337,
0x15ecf1418781a6e58e68004422744f2a26f273c520a552ec843d398724414e780066ec84828be1bce484205d4c8c840022b654215c9000730a34420df1b6c85ae04d0960fd0b321000c10503371c24146f39651837c818d2,
0x14c275fc18d3ccfcdf89cf0011281d8402ae028e7c4988e63881a8d1c2414660be61a844fd02539e00113b9381702a04406808638cc903140a35460e139e000e69cf8fe2644e09780ed653440489b01a271ef03a7b85309d,
0xf237c658d21b6a150689d0767c052a2952028148000422384828be1bcc35c98a44429a0e51c7084844000800fe16d33a680008ad93881442001cc28d1be32c690db41a0ec1f1c76b91b82d8812de8440039711a294e79f0,
0xb81900c08c3747cc2604b61a6f8098841005c0e780039e215cab5c1be32c1f20f2ae8347d9cf00073dbca11520384828cc17c37986a974421e4332686b67282004c04a7f4e780014c290f828a07637c6da0d52e001cc28d,
0x152a1ce78004e46bc6a02706885cd78005bc8ec4a09351c7340041581e0260044491076e2c4748a9144e681e0340722eb3279600c0200139f1fc4c89c12f01dacc0480c7b85308c31e024001cf15029c4c09b4531d4c7885,
0x396d80298551b835c64a8038e058d78723640fd0a8e31a8a214289d39e001e5b2a02e06403420845092129bb59e1482a0022f86e801c7c3b6000278510ac6edb201805272db00530aa3706b8c938e9d40b1cd35e1c9260a4,
0x35e1c91d24c12824d4720d000f2c0c84d84a6ecd60520a81d8bd17c37002801801068525088003b6f2d8284f0a2158018040026ecb78290fe71d0680002e06610422849094dd9ba0a876c001db09e1442b1cf376d900c029,
0x5200740b420845091088510ac6edb21cb0521fc29b605003706b8c935e1c8d903f42a38c6a28850a274d78003b6f2c28856376060149cb38e1fd4800041a0740b420845091088510ac6edb21cb0521fc29b605003706b8c9,
0x42a7341a0a93cca88001db79613c28856376d900c02939614c2aa801b2388e7a0d0f29d8648cd434a3467a970008345308c686cc012a0d000bcd440ad1c68ede4a1a1263fd81a0d000c14f800379229054af339e000e7a0d,
0x19a869468e335e000e6aa242a0fc1a1b00e48f198893118a1ce68001c63514428513aa88002a239a290e6800606a387fad30025f4b9808642001c0a8a1caa380033039a2350d28e1c63505028539a0014428717e38c501fd,
0x19237862a1551a9a41f8347d515de61cd00076de584f0a26ec0c36543414c2a8d719237862a6c39e8554425d41a0804648339a001b31af52e0740b420845091088510ac6edb21cb0320a4298555003647132139a1e53b0c9,
0x605650680014c2b5439db000c14f8003008005e496f12c14c2aa3647e250e68007ac6bdbca0d398734149bb0a0145b2bcb03a76cd78000ac1482a3cb2f876c018040031f106800398d90e681d02cd950d4200a014c2a8d7,
0x14c76d442111ba39136a1b190d6c00282422a5de4a0d00658cac8ff0360bc1830d024cdc6caa2642875340e517ea359080043687072b37000a00beaa20a61993eb210002b4eda8c1b4a5c000e61c43710da11000f25a1803,
0x9e144e6b216f2d6c6c0db51aa290e3d87923659b80305e5650e00015a259462fd1c80bd0e21c000d6dec3c941a844019632b23fc0681b05e0c14721d66ec34728c0190049463da3fc9a1350930daba91cbc7040c05ad800,
0x210d700000b018c39ad800792834018802b206c181b3682c34508060267a4b816a06e054332f14fa0808621851a3950c00060a00c020012deb4c2a8227aec3483a8d71a39474a8266e0000b819841088d5c2484ac84003cb,
0x60bad8680200c59db3000792834018802b20c1868060265c0b510c0cc9f5ae00043029856a97510399bf83c6b833d5020f12c06c1828a61a358862836162850c0004f2aa8360a13860d81bb5b32a6704b006026a28b630e,
0x72c36d4509632cbf47f01b060e2cf68a10786557500a72a000edaaa18628541b7c12c0d81b9956b6e58003c941a00c331732fa3d5ca8004fa9f02ab940001983c96a726001412800aa8606d28d514d705309632cbf47e01b,
0x3714bb94000f61e4a0d1b800c401590360c1a0b0d142018099e92e00ddb610c51ae3472b66000a01360c56b8001b3379728e542aa8143036d46a8a6b8258531965fa3f87e01b060bb0d99ed0408600026c190e54530ad,
0xf61f19fa3a2d404c0610600ec34ce092122f6d85841074571cb8003746bdb201810a3647130b67e8e8e789112a0a1cb83542ede46a28439e000f4aff05c3e17ea8312ce5c004177bce58002186b8155b3394502a09bcb95,
0x50e00182803008004883c92ce5bc298557ae734e78961322719d9a00f801cb51cd000bf55b91939e001cb9ba39e061859cd05273042a3a12274142a831c229054a878ee734001cd3e0594428a912c02003a3a330254e6800,
0x206a0d91891008c2d618006c8368728cd6bced41a120586b05bc8d42328316080051ce05b20df51c001e48032e600985a870f68e99189101603d7f960068a1c002873985f4148082caa1c000856de8e80580f122bfcb0034,
0x15ca88d7a1a1080b9a19cd0007340e8162346acd99cf0a615498a8712ca295ca8e0f61f11d2c35122656082835c0b986806026b588d0007027c90d0e912a2446b284582001470293982151d24c0e8b0d44ac1132a38000d2,
0x39a6bc428844782554621a052a38530ad52e398713e14f89b09a9410e91a15d8962808f89a80079279c1a16042a3f1470006f2a106a0c24d8a30000020085cd4480051aa3070a87000d8db20e21b276de48032e65640130b,
0x51c0010c9412820000c01b2b26de4600300214cb79cd000869bc8e35443645dbef69c8805089d0407aca0800376060e58530aaa25858ae1424d4e82851c22f8828cc4c29818699c0e402d960840f27301482569a4d400364,
0x2fc5cc042c3000734a0a8e14c2b55d8530d0b04010045b25641402e79ac3409ac3000c2d758a1006564171ed3d2d181aac1000a25858a1572c34ce04105c031702bb0000180996a572001e48032b20b986b4300c04c3416a,
0x118ed40036f0a61a11e3813e4c2dec89300401143975214e60000a112a741422856f230470a6770200144b0b142741428e117c33130b6f00023c57a3469c0016181d02c6cc29a89572aed859651426700580c6585a842001
]
private def tok_5 : List Nat := [
0x2de734000bd5865042a8163664c0003980aaed434130478e04f93417b2f1c4989617aa1dda0ce17a0015cbb5004598783c7142e04ce194016ed4001f26822985689648ea1e4106c1a436931bc7000c2cb2aeb7020351699e,
0x2caed00b3c72e6020be885474ed448bb400000c00c7c78e0019197301601cce2ff00c0dca6bb5000c14f8003220f24e78967680015cb0d0440c0229ae730000d981660a00c020012dee0400018036074acc8c39a00c00855,
0x76a0000301329aed00030566e00c008855a68e99f8221220d8f4b37000ed00d01c8bacca3a9f0006010008962ca59cb7b1401014d683b510a70593025040234f6b140008e99f89112a0f8cd160014ed40011a70214d44b0b,
0x7c20018a3de03407199475076f5c01804002580b396f0143ec299552d8e5c3923a67e2444a836518855ef000234e0429a89730c2c3e33702cf1cd5829050ed1868305a0ed4428722fa70c028342c0f780023a6462440599c,
0x2340680e3320766ddeb960052028e0885474244ce1d050a41c8d000234fbc01801220f1de4ad339ef5c4b022514c346f90771a4680030502c6ac14828768c35da83010a1c96817d3860141a1607de001c0b320060100096f,
0x1a8a150c00041af745f8e31c89994bbef000ba5ed346206421c9a814f838c6a2857bc000b280d022580103140f62149aaea04404986b14000a28a09350f82f58a0000440bd86b46392019c9a8a000f8429855512c51ef30b,
0x544a21600bf580001a32e97b4210059032fa6540410d332a084b108792fe0001650105f4428842820bc183467bc000a09356de1f0a08005d66cd8a02e61a018099700f84d417bde10a860e810550ac50002187dee4d3e8e3,
0x66043c00085108cb15a00061a7a5da0392620009a87c2604c00015962814c9897321ef78172bb61a7a43e0060264d41783729a461fc0850e45a5ad8ad792f61a1a42460445c9895118ad09a2c04f874082a8521e000710d9,
0x15a5043d87226a5a4111e906c0ddad90f0005055d87c26a088f49ed06c0dc103466b6210caaec12c020cc941000594a080800e089451e93da6dc138202b65040010f02c6cc29931090ed0ce00b0185355a17d00a6785308c,
0x4011448533660596c9592821ec42935044c340aaea0520810e1ed20a275429d021e000ba9410440bd86bda68c0180990a206e4c3427d2820009a9300f8a39618ad50e40ca080061628487803002f1d75bc92ceb4c298a6,
0x71a37d4380026008986806026504010042cc5a0ac82f7b4d18851030d0e4d3e930000c2cb80a11007a5a30362820009a9300f8a38530ad282010ac82e61a04d5cbcd0d00a0de930000bad608030d05655c82e61a5040010f,
0x4340ed0a9601f6a280030d3d2a1d5c8270f84c083b634f80d83cb460e490cb60ad6b68600028d71af74728e9108a089800021e154d98162601ec42935044c340301350e8710c395142f65bc8e3544a09468da21e00082a8d,
0x6d0a5c712180005d5ed10a39e001f08530aaa258589c32e73c8811a0004688781a03917599475006010008a12de14c2aad036e860110253822144223c12aa0d4507c5725a8ce00c21e000e82855064144b32750600146363,
0x15f1d5858020084489a81636614c2aa8921e000aca180aa6cda0bd94662983e1eb5704d41002f506215450ab3e4ae890135000f39ee10b514001e63da214a0c002890a66cda0bd94662983e1eb26a080179cf10aba885b6a,
0xe4c497480661a094171e72c60d40696026a0009a87b10a72da102241a0818696000c035c996d26a000cb2b622644c001755d20bce587c2e00198682505c58c0400d330580568353ce4d40019756e4408800021e4685708f,
0x2c079356822685399651a000b380661a5d8110683968600009b1466549a8000a615544913000c2c4d8a31611757e99523202c062b522044c5308c7928c19800302c4d42a86c0e25c0c200601ac34b182e2200009a853,
0x10a72c17952544268538ad32c660068b02c6f641410c79af74402a2000d05a18a3160200f4b4248409c1006d38ca88002895b2861469750f6214e582261a018098155d4080149ed14c23054341686c444d866330f5449a8e,
0x51630000110004011991137026cc0b15951ca881102505c72cb187b0f8ad44d0a715a6580680e5b48618d80c26a575a202751c001e4b4151a0340889b1465a0cb0061185dd180680d85ed5a80061a018098152cea34b407b,
0x4010891133668cda0bd902c4603e09a14e565599cb32cae0f582f04047c55c6251404c428c01005dcbb00f180000f92ba24047c001750160500790a32a575761676ce27c8f8061a838d229760e84d118a655842ac780c0,
0x1fe2b5ec11800001809970240000e582205ec35a32e97b401809a87726420b6a6d6d2408612852300000b81903cc86104220ac1482a4242f9094018040026a8a601b21e001e584f0a2158991cd21ea388d08f15e2ba3ab0b,
0x4a0b8b18bd1fe409f83d851029959800686f75ca10c6d2a380019c33c27545800506f69b490826800175b0b006284ac9180f6214e582261a01809a876b8fbdc996d1feda5413792300008c07c240c34ce02e016030b1b2b,
0x2c61f07fb2b7b02b4e780023023c578ae616d05eca33004010890a60f85655c1eb3960808f82f15673d450852300008c002008a256ca182b2acc3d88539608986a8702a87175029230000ba80b01e4d0179cb0f81a145a8e,
0x2d01a09a1cb05e2f40002204a0b8e59630f82f5f821c792f607f8bd00029856af343800175b0b006284ac9412820003d885396089b330d50ee5136a8218a73c001cf00c04c9007c396088a0941000c34ce02205c02c061cb,
0x7684d0003057aecfc018011f03506816772ebfd9b83542a4d00028450a3788c0007026cc0b11817a23c578ae616d05eca330084485307c2b2ae0f59cb04047c178ab506a28428bd00073ca08020085645eb0d00ca38b3966,
0x38ed91b18741b2325349cf000c34f4bb404e504001340f62143914102cf1cd59b02e65f413834010ed0b016561a014172d0268001828030025b0a600a2c0080e5337044a1d869410008e84a8912307409a01678e4c5da848,
0x73c1130d3d2a1c1b26d68c3144228239e001b236f3a0461428951bc8f03ca908e673c001732b273d86a875721f1fc13005e375b21af52e211a19af0000b8181630103ccbe8844782548c1d039e1f15cab433802ce7800,
0x568534be80533c29846330268000d787b10a1c8e7803002f256996c15a028b00203867281a8376b66bc001732b25f40416505cc34032872d24c1ae0de1942fd3925d1e473c001af006005e4ad372873c3e2b92d4670061af,
0x7026cc0b159268a881102e39658c3d87c56a299810fa3b6871440e122000144ad9430a34ba87b10a72c1130d02aba8100293da58c530ff7b04d0000bd0a615489b0b268468570bd0004d0509af02cf1c988487686700580c,
0x220000428723825b01000a88c4480023a67e2544883e2307407c0d41a0354aaa1542e0dc8800017a4408d08f15e2b9859122268cda087c134298cb2b83d6fe88fbfc8c4030ca89f48affa014038e2a185e80022000802113,
0x226c4e1672de14c2aad0224440509180f8aecb516500e02400118044c34f4a8706c4c1a30de19441c422752300008d0253942111e095230741b1a8c1f03406aa153b60eccd1650104600030d50e4c1b1907234001eb910,
0x1da4400030b5d6480508ed338f600580c15acac890003960c017bcc68cf68818c00cc5cd448eb5d69b4769100009f13e8b918000182bd71d82f4003d00130720f39621ef2c6004f0a2158991cd17a0680e45d6651d401804,
0x220497730d0904c00030b7b23b88f800792f607691a0004403d8853960c017b0d0264607700202ada56caea1740a50e910000c2d758a11da7a5ec36906e2b45a30e4da41481b8f2300008807c0b26cc890ee004a25b4a18
]
private def tok_6 : List Nat := [
0x8c704d2709547018c981321dc0080236932465c5d0b81da02c0a09655c6006b8dc0da9ec980005d6f1c769976d22585a0b933ea70068111ac39cc22780da4c80022b4542a513866260008021922fa050980005d6f1ccf97d,
0x1742e0769100b31a4d9851430a24880003960c1869e971a0180983720af3431967220171ae110000bac019592301ec3e059224448001cb0600bd869e90260dc8c2ee0c6460000bd2611402cbe117a000e5c0e81ef842785c,
0x8c704d14a2412a46077002008da45d0b62601b51193212c89c3317d02a050ca118000654cb2a053c3d899000454de031a282ea258059952600008c1315fa1144b3b444e671bc00c0daf3511879230000890ee004011b4959,
0x33f03e024638268a51389511b01e033e906c0bce915587802df8c378be648e180207ebacb000d260000018045d64600040e8371420846365d04c8800023e2f4530ad1424408c4500b2058d98bd00072e0740f02c6cc2785c,
0x9c6cc0b1592244d077002396da43e46916c3b4289674300187526161a844170bd0001382d85744c138001592240c0178ee61a7a5b48060260dc76bcd6b61c44016c4461389a0007c2c14cb84e0b81642d85702c258e5a26,
0x5d628476b691687dc5993039681c2c85a17cec098000086111adbb43384c00032232e13c2c89639667e0784308901231c1344f01e031d58570aa144262243b8013692883b4890005d653408912000f2c5e91f260298568a1,
0x4605e8170326cc981972242582b99f35e3b8013691742e076aae5b435c6e27a4f618c5e8005d63b4068116d2610c18b40c6d54d780015a4c0770027b2da4508ed288018ce1343961642d32a260000218446b64d0003ca,
0x8c704d139af044c34f6820382bb1b406621cf74890002883ae172036a90c05b0b78667dd40c3417c32d4e9af0006e8e60630961311630d3c225409b29260001ebb850b62cc5a8ba4067dc5ba81196331c33dd096088e6112,
0x22405d909af39e3ae171cb16480c5b0b76ab0c219c343a081940c538a22f4000cc196a74e8000286540009cf0007dcfb0b63960020e41e35e001ebbc81d84c0003cb5fa5644b0031d8004b784f0b8164890a615a1389840f,
0x2243b4019593a42c8598ea5a8170ed83061a7a1da037224001b19ca17ce355402e1a4594e3bda01a1cc1fae63b6000fb9ff1687480014c002018acb0a3380c01700b37471d748640e6728e283f2240008d0bd03006c0ec8c,
0x71ae285d2180004482dad4368480008ea61ac15e8845082284461c83386783d066018014bf1120004c0568a1224504ed94c0065641802e2ca71c0880d0e661089000002018ac99c0600b8061c70e61e8331842fa014ed800,
0xead3c598ea7862311241382503db2a1817c0b9541c81ee198ce2b92240010e40f05e0c231bcc61a7a20981400c04c1bad60b8ba91497e12a194f01c9052874003654300b8e40730f4198e29ca2fa0fc0a3cc43800186905,
0x39eb7c75c2e0a472e180b286681901c343a047c003cb23e15840c6b1048ac894510b3116299b457315186c550826c43987a43a030ce0a112277582827006004a49120005ecb517e00a874001121dc010acb0515a2850e85b,
0x23e0b8e38730f0184329ca2f85f42688179802c0819c30804c8f8004e4004030ea338748058ba16c2e076b0f6c6c28268f7394a783206112c5f0290694509c80014c5a83b4e90b2166d8c5f2a87ba3482eb8f39413539000,
0x7f8fe9390002606e88f8ee004012463d96ca2853902e38e184329ca2fa1340a15223e00139153288019390001da748598be550e28690f714ce3cca84d12c728cc86401a5f18f8526fc9c8003ca1429c88f8030025308f800,
0x6caa10030ea79ed3c2da85000510769d21662f9543dd7143dc2d99c32a04d5c8967261a5142840009c96a1201d4670e934f0182e0768b430854d8534b7f50b9fe4307ff0ce0043444add456a7800016c2722b80020644183,
0x1ae3713da7b0002cc5f2a81ee67009ab902a5f82d85c760a1c00272240b50da19c1d41040634f3902d032b4b43a1854300050aa1877002008f64508915f2a14003ca4e4480508915a8bf0750eb3a4dd45c2860009e077002,
0x1d43b4e928600107087c1e21e001da19c01603187bcc29a0c0348015bea140011f0a81f83a9c550a9ed430ee004011ec8a1122be53d8007949c8508915a8004752f93a43ac5c37550c001430ee918d94171c80caa1ce91fd,
0x5189ee0784308918cf095282625405a293381864701344ec744985f79aa34004452f8204410590c8ae5a797d3383a80a00c2e2a300028750a47e22a862f8a2000043088a1542800006004a628700020a3585915ab515cb0a,
0x30e8a0e440481301a0428e000c899188151a0008913003243d44288000f29ec8ee51800146a851dc0080248c5b20c14611f23e00143a8523f1156f97c05c20441059456ae4d899c0e61e80621d50a001440ee004011ecad9,
0x50a065428005104c40c90f53a02d46aa25211154317c50c0002184461eed151000338654030137685301c9e812c66406a972f81a432a2853a0004088245061039a9700002c0628d51c5f04146b5dc2b41c9e852000034865,
0x32ea3440882474191470193c0258cfa280ca5f4090085f8a180030d00c04dda1202981647680f52e6104b0733c0e290c0281805288128e00015887bcb510001428487686700580c5dc209e597c0d3115e628e086a1400112,
0x864f96183e745afa14280039476c2e9202e0670061db000c34f4a180264817705906ed95b18b950c00143a8650a2849832251a120408828d6bb8da0a00b2a39d30b81722c8ffa8500040c823a96d82e54700050c28448b22,
0x329e0e30444f7115431200b68ad1186e4f0000ce3cf01816cb80ea3a4d3c5d0b61702d130a061c234d54286000a140b017260f2c508811051ad158ad50c088129db8a31142d454573154ce1f50160304a9942e077a173e3,
0x338f3c0605b2e08747507a3a4d3c5d0b61689852e8dc0c8e958d09651c00139034240b51801e81d4030e934f3082e85b0b81da2d1fd153696ff2173ff86100219a258682b454b7755c67df68dc74298440865450a1800112,
0x51c0180994c3080353c00079ebf02d8eb00e0216a1b43083a8069d269e2e14e3751ac0e5a643b2bb0e61ba8e000f2d868812408ac2da86000a1d3c131032a19731c6072110f41c588aa3803120298138068a614867d3c000,
0x1229ecda1c64e4a400004808a4480ca7b3bb1462ac544f600003013768530c204101a5294e8003380317704808a104890194f71154705b0b2ca9480003628743d39251c00143017032a1d3c43c142244cb9e13c02582699f,
0x43e2f87baa850a0014287e0ea9e14801602e08812bcb1031ad1585b240a74ce0a1122281828ec70ae085a8df5389e00000b0185c577184002f8c0284160a58df28ad01af9d84be812a8b43217e0cb114e429d000a75480a1,
0x1ee174ca97d12c1a432a2856a0015c9b40d21941ca2a4507a054ab30004c08fa9d000f2c891e91031ac1c8344566d0e31ed0b417039a281522950c2296cb04e07c12520001868192a6bf0768913a4670598ea01650ca282f,
0x30c06434c4580851115a281db024ffc081670193f1b1204ad42ea095003154e8001702c8ffab3000a400c9442863b4e90b353aacd5aa1f81e11017c118c6f34f09458262544980f45289c2e87487a8ad4e80017caa1c53dd,
0xfc1d54e85b45620434bcb2f6064079445080015c9b40d2195152283622a4141e053a001913171031ac323a91405f481c4574ca400029d0fc1d548019288a1076a1f08810cda1450b603d1597b0d2a100029d1041e1e597c,
0x50a0008911f03247c0028402c05de5b0d60a2044146b00c04c0a8a115a8acf4a1850a16c2e0595d45f5b28200cb03cf6a288c629609a295080015cb9388a9f5b28376d83746e38a50a0014280602605559a84142244c9290
]
private def tok_7 : List Nat := [
0x572104329b151c000ce00b018fc4ca09550a1d54705b456ca840a850006d0209b151c1954700051a47c241b479a24c56a8553a5f034865450a14000810b8f311104d7e879df9a9d000f2c4085c45088832bf45c0fcc171e6,
0x286d1480750b6138e322b80020434c882f4ff1fd112000a140301302aa388903056e5f95a85d0b013915a232f7000373fa910715fe11200019622ab656e000a1947032120891120000c0171c856c000be17d0b8ad4001b4,
0x2c05c113cb2b2c14408828d6adc50a2b15a47c2c85b438448002b933802c061941268a03987a43a47c002b32242083f0787965f1911860321a55b8a123f01114143091024754083fe802030dc6c444800112142244c927b,
0x1d8a182c85c260288569e94307801d280126f68738db4509e439a7800073c759cb1643a9018b616e824650be40d03e08c634fb04c398780ca8916821c50c9c8221c04f0000982df11829a42a1c000a313c0ee00401142112,
0x4e42083f0784fe6206500800eec0ad87d08a104e3a720009ed390690ca8a914093152dd9390004381d42da724567004084576081c5f272000870e085d0b08990e0005a05c0328072da9ec0027802ef2d8695910220a35920,
0x4e4001ad1c12fc2d85b812502528828cb096e3c8900017aa2089018036076462780989c80b822796564408828d600515a7f5081742d05b3942f4001202e067006284000248510a03ba9fc001cf1d672c590b31d480c5b0b7,
0x7c2317b290000d68e08b616e13021281518528660a14f004c0917e50a000ce00a1ee679538a64f00018681328e100890570b6611ee80a20a5541383739e818759120004c08927206e7a4510a1652448001c76c619882bdd,
0x3382984b3853e02d42083b38c51c0c1cf6ea01c489a05740000600a308ae00013050aadc510a18eaca59281812c73cd000750a0014801328e100229c73941982622b4461b4c222638afea003fc910adc0019c016028ab99e,
0x28e1015d13050a9c81b9e92aa2745080a33aa140005b09c1c5eea2320a275c28b51749b55d0002606dc0c14151828542800224a142b85b09d002442b82aaae80994730811413bfa39eff0759c540c80c1d0cb41044800327,
0x20a32dc7a81000bb8200372ca9c80917e4e40008906350ab002d84e0e288c4eb851662d45d26d4de37c6629c3ec2440c475224000982bb030a3050a907681002282729471cf344789912625ac000073daa0eb57600186813,
0x88c7b40508c14c274c6a81000a05078b54d84146fb8f5020014285709c6115c4007f4556443fc5800601d28141e80c5aa85000bb8e2837580000982853d25544e8a1014675428004e40601d28141e80c5aa850002d85ba81,
0xae16c27400910a1592a21026b043187147688c48912000ae0c21557f4ff0e2818074b004609d31ab040038570c2d46fa065800005309670a7c05a83b88c714050182aa80d0303a196e194280061a04d428635744c14083e,
0x3b62f400092144281c28b5534a706fa810004c0512840b876d5ba9038204c260422fc594091db000088129db3b600186a860264809805c1447a539018074785e609352e8a0080652fc9c80016f09e1642e112502088129ca,
0x714860872804e40018196503012cf08931288b14280014c258f6b030789c80006a0d614d159db000298569ed79a0d41bb6320ae35c78df2240005e81e0340722eb3279600c020ec002449440811051ad15a815081642da72,
0x1d8cc8ac963036acd858a13d29c88d2187142050f8e421c0bc1bb6e7980f008161224000530ad3da895e6a2a0400de3da720009c80d01b616284f491223486040b635000bc873da71a3a4890005fad68e0ae016c9c942840,
0x50c001ae27c50a000acb5a36e00c0c30b1427a5394617ba13c829674d83ad390001081e4e08296c271c6535c06ce3c65a72000ae42785c2fc054091120fe13a30a2b7ba2744090521cc15410ec174e14890002604485c0b9,
0x3628585a72000ae8b31691d6fc536bf31742d8e220f034a14001304e42e0763322b25cc8d01b1d629985a6d3da285431e906a9c80027203406c8d30b14c284f69e906aa19360eb2cc13c2e46150a1e53900020ae35c78df,
0x16c9c9b18cc4f0285858180986dce50644e400022b985c0170061c133813050b0b4e4001868060264482c87c5724480011210418d39002008a248996660a1fc2746113a448002720aa1fc384617bafd882bf550a3b0acb05,
0x50a00142a721723b1991590360c159b0b04a284e519c56802d39000008a25991590c80c01717d38e58c0728b33c0305317b2341cd428004e40680d83005cc2cb29c71426700580c5685f80717b33c1cc5311a4e4000acb5a,
0x26ae4bf05709c5ec4e81060a3b140a2c3222353900050a5658281b13a2885099e44a7adfd3fd7f8a14000031d8004c0a810160300522c32267846a850004c139013572170bf015024a140d82e2ca9c8002e038210426165,
0x7e667937a6d1483dc661f06b00b910800260a25428840b8e495a1cd016c2cce0a150a0014281a0360c01711a3985945302533ca1c0717d50a000ac9b73820040c025616a1c50a9050a001390550fe1c230a2b10221542806,
0x36e3b00c35a6162d850a853822102e1661d69793626f17ca1400025084b40a384f08b184e387950a001428550fe1c230bf67ea8844e8a133c899fd3fd7f87ac0d959006028c0a21000c14018ec2ec884c0b851d6fc4050ba,
0x52e5658281b142c2dc58ee442000020ec70a2745084e33a5a4052970002d45d26d4de41548000260a254281a0360c01711a376c2cb29c715a2840907952020d1e095330258f302762053412a85000728be82550ea4000159,
0x4e40680d82e50a009448508d28ac510ad23e4688f8006165945099c0160315a32c6565f856808234a208fa85000564020012d4b40060253385a4e08a10bc211c930b0ac735390004e420831a2100c04d428550fe1c230a90,
0x71e3ac8195250a001e7884442c3c2184d23e7062881b8a9155390ad8d25f002287442000fa1de3ea25539000016a2c0800f2f25f4a985e1d83adaa22100010c269ca23e001e59124421643d87c57247c2a87f45644800130,
0x52e74228c5350a5f0018ec50e5100d8eb5a08182d1057ba740000590f8ae54280050a06d6f9cf36e51c760eb85c111b1b5a3a10c21a4333a00000228902a5f03217d52e00143bb42985f0220ed374748320b223ed8c82a09,
0x98b410e21c0007403f8708c2f7515bcf7ec41441806026fd5109692f05e4270591024384e91a37aa08520631742d85c2ae4ec374e8000016fc5f99c40ec1f8bda262fc0284e81221c67d830a509af711080026088403013,
0x65c4b19f5040b8181f18de135410002a0020bc95a016135832820004c10e17c5be06c1703023f1443dc698a828856c553389c80584d79847c001ba0bc1888f97d4426784ebe944447c0001001c591108000080054381b,
0x5040018304309a9fce643e3221f91308d458a700021c5bea5cbe01b05c0c14294a3740483117d4380008f87f0e118515b2a724fd83d8817ea4694e09d50400c02287302131f89c37e647c0019e09c6c1f9bf12d25e402a9c,
0xfe1c230a2b7ec20dfaa9c13aa08018041d8a1ca201b0983ad019475c26fc5b0b70881040903a8e052dc3103224001414510f714e2a1784ff15405b06322134469f35040011304e7d45a5f9bf15380014e00b2f02048d282,
0x22528cf82e12c50dbb0eb438000ce00b018a359194d28e4683900205c259111923e4254e800061a01809a9729a4c5858a112265c8f8122fa20c310844784c40014a33e0a04b1e023e00089017032078879d023e01809a1c,
0x7e4fb1fa1867e40019c016a359191a0e4258e19e6084870001d0438a087700202865048b8b1662e8ff9d00011f0a681129467c1482e12c7088d0825040010e00202850d4699405c468488963e48700047c61653476891
]
private def tok_8 : List Nat := [
0x12c8700030b2c00d10e09150402caa82e060594041730bc18d5b89657420635a281401cd14bd62f6fa44690407edc1b7101438000e61b007f0a0eac2a856ae80011a3271ac768a06e28a446ab7000a34c911a010258cfa82,
0x6167400017d56e740e800052eed10e0003a0870750050f61643e3d133cc8da89b511a0518596076a0d01f85e7b8d30868d5752740000560a2468b989601067d5b8003a03aa1300533c870770145667fd0028d1743708d2ae,
0x4c42421c3a0adc312b451202d8599c1424c40017d56e009448143281402f063574108171c256e0015d22c12a250f92ba00028849a223e42555d000616284ce00c29a014cf1601182981a1d356e000cb9d010618944bb5,
0x166e2d5a000016fc4c93f312270cf904256e00185891568020073193285803180b068604d80110ae5ed5a0002f202c063f1324534bf3f31d63aa1306336070dcec280ae10a1542b3aadc01f8ca2c29a47d2b4000011e39d0,
0x202169d52804ea254468be196751d4b8f078204219cc5000004b11a3c11ac49ab7000f2c988550fe1c230a2b7ec20c40bf5234258cfab40245e5f8bf33881215bbb4004ad00030d090ad07700256e5e4c08141da648ff891,
0x586000cf8085843a8e90ba16c2e13aaae2029d40014429a045610003388880588d5047504aac10000b8211c2574000ea08d458281149ef82303d5b80056e67c0401201c5cd7e1532a2f3ccf0631da044e90b21663a95716a,
0xf3c030135389d40901533eed04b0a523e4684907e458a00001792fcfc43f3f33889d40017c2faa002421c58667d3a80e512050cf05e0c6a095d2c156e2444880012c46a35a8d12602c0846a338678468a045277a08c0f,
0x7eaa00242824ec2588d081654ed00a89100067c090086542053b1d21642cc752ae5844040a36a28a1353b0001742d85c0ed55c5d8808dc0c69d93b0002f202c063f12fcfcc3f1c32346c02104d12c538eac268570a215282,
0xa02358a215a6718500b1dac3ce938a09a10c5f0c1440a000011a14c2b4cf469020c3c26843398a000017d0aa1fc3822b8c25e5fb09d7e2fd51304e7e6fa93b00032ead00c90f12220c4222b1220004887f0e08ae30bf6,
0x33802c063f12f68740700553a528770023285104a8ed7102540011a14c2b4cf46901c0149a19c1427b01a14828c0b8508006b64d026c6f268001400060240550e2853411f01c8441423b4f419915b1acddb640bc3ddaea82,
0x33c2540017c2620648789512c20a358a215a24e351e01181215d21c3386780580e00a650a500212a0008d0961482a4cb4690204d02421c142258002800260558daa20c66ec9a0005041210e0a110220a35a2857428856873,
0x1042504b01908810cf01b50610a21314728604c0100733d1f0c380f142001858ee716e205d096000011438950002f4ed9120380740b1d01222544188445643c2abcb2622440027612a1543f870457185fb09d7eaa7003005,
0x14200050818036074981cf9183ae171cb1642cc752036ea2da1a433860d543f07517a8985422c126ab8653574d61305e3dc1420003f85b4f62f40009532e2684c09b234758fa42b81f0aa08a291508903a8760e6c8898227,
0x260c14018041d8005c28b316a2e889018036bf50189a13026c5b91a562a203aa181c0130112683ea898540a1000c2c4d8a31604d61b80a32c82c5382023479d4443a4450e4890001426bc87a88840f2c8d051134734cb895,
0x32c4c477002290e2c518b026a8889922c0162d8318716d2a24ba86a262000598ba3fe5200030d3da04c0ac423311045822644aa30400630d6a249a00061628c58135444031f8bf4330fcc070053d2528171310002840b017,
0x458fc5fa0ad7e674cf437c1180c07b93243e2d8f300061626c518b026abf51122c7e2fd056bf33a67a21588c05d0a8cb1653cc038068932fa530328061d5098c9c281d66c5a686b0bc3e9cea9619476c0011a13429c56afd,
0x13e76c0017c2fa038029a02983b4ed8632e6d54759db0008b11f0947fa771fe1db000f2c988823cc3b9859db1462c09a8754448b0063f17e81c056bf35dc74cf4041118139131b143a19898800290e2c4d8a31604d57ea22,
0x9a3b45836a5543f8f30003cca30eda1c0d6899febfc3d8110f545513f15111c510bc6eced8002faf140700505c5290e0001462c09aa2c4440303785f3306ec0284429a7980028c3b61ad133cf37aff5da05e7f8111119ea,
0x7f476c271ab3661783fa26446ff45189f7f87a8f60443b6000ed8ee004520f322b1462c09a932458888058b60beda4ba86a3b60014606b44cff5fe1ec0887aa2a89f8a888e2885e3768ac0017c2faa24080050c6514a222c,
0x286791280e0e661d358003cc6743586a0cafe9133fd7f87b0224723d51544fc5432a88e2880b0bc61cdd00d090531e78063cc0003f0754588945422b0005f0be8811048b05419d44a0400707330e7980011a13429c56996,
0x1da35d7d2af1267980019d6103b406b883402d049b764ec001159e63cc0005388c3ac9ac001e61dc0093586b0d4899fea767f4ff0f60448e47a84f99544602c2f1753cc000cb19e134019c41441da9d80017c2faa5c40882,
0x1604d5c8a22016031f8bf47e68845388c8ca4c4001965002b6329e73d10ac2104d854a08242e94421f83804e2fc6c432a21000bbca705f84c6b2142820008ad161981041e0071865000014626b3cc2b53b0ee00452155388,
0x44a8984106b4f49f8c40fa3b20008d3551342b6183c532d0ce1fc343b310a20a2544c18c300800d69e93f1881f4504000952626bc87a88840f2c8d1b30a2268538530aa44cd5996438c2ca08a3262000988193b67984d8a3,
0x3006c0e9cf9183ae171cb1642cc7520316c2dcec94121ea21e5b550a24c4000a713c230e9af20742604da0856232cec80028276456b768690ce183540fc1d45ea2628200115b548610ce1a376134f14cb1d90cb0fe21441,
0x282288568961604d5113f17e8fccf49e704a5040022c44a2c1fe8963d6269fe1967f45040011a1342b57e9960370fc9a0a31604d51100c7e2029fa1987e6038f496305c4d00030b3d64d221020061104e62250f84d000131,
0x5fa5644d0981363b00099d7f50fc051550747645119c3b61d4272265081fc9a0006ce76cf6a35044095c1b6820a37c6daab3b600221020882705132240d076c0022b44ad9dfe8737f8724f6a35082089edbcd706410ec800,
0x444fd0ecbf37e24d4ce09600c06cc6959006284001e93ce094ec800268a202884f2347344d0ad5fa658a08b026a0300519801c58c1730d3da081ee0fe21caac598b51749789a000616a30899410004d0408822820600dc8c,
0x185c4751b31686352f931000520ff93216c6cc000b71ce3594f98d000c2c7738b2904d00011a3662684219732c89856bfa7fa1d1fe1eb1462c09aa2301603038187330038988001424c40b0177964d05389e1182a08d288,
0x17c87d038b43b6001460830c4211133fd0b01d0d59ac0ea10d813fa7f91c8f509f32a02cc397501a0087594c6963a8c68007961904285c2620600d81d358bf4acc8c07426cce9550144c4000952622089a09b1462c09a80b,
0x576f483f075124895108000c41919421c000654061ff28e818221b3000254c689b1464d40580c3cc520d99321d42d8ffa1f08810ca718d0002f87baa83fe0005a0b72642cc5d1f73cc00007005294534a60440823b5c51d2,
0x7e888c2ebd17863a9108007962142e08231a0624703a09679cc680012a2584d93532e02c0608c2e2f447518d0004c40c98d036074e7c8c1d672c590b31d480c5b0b74426cc4d098136ac4659ff4105181d13100028d0e355,
0x56cfa1171b30007ad464421091051318d0004c45389e150468c681944206c0e9cf1d672c590b31d480cd98b616e2604dab11967fd041460744c4000954422604da6b5187d04204344723838322442000ca9977e2230e9bf3
]
private def tok_9 : List Nat := [
0x36bf64615913426cce803002468052fe1040e9421bc1081c1119ff0007fc4d09b12c7fc001955fa6580580c7e30fc0530531a2c0d98ad330038029712dc1e43a2263fe0008d1d9104fccb8bf400cf8d11b0d7ca2103d3e7,
0x14e2785411a3b2208d98180360ea46159378005420840e088c9880012c26c9aafd016031f89b3366000ff8a313e6340c01b5fb230ac89a33a468050822aa0e8de07544889628a7f8a66340009631a26a1f99631a000ff818,
0x16e32d589310000e81f15588c028568001424c487a88796468320850b8268539cd5fa658a08a31604d40580c01465c5699801c014b41712dc0087587c0f2594173dd61a4154826d2642d8508002620580bbcb0c82142e18d,
0x16c2315899d1963300538d04a138320850b86f16b9670ea149122260d01380018d510204273671448ac2700075aeac3587f38263400278026634410816ce1d42722444c5a83404e000c71d6bab0e41fdb398d00080d040b6,
0x1220004b08c02e230001d6120239149f482303c4600012c0600d81d918bf4ac99d13200c7600101463caa88f074e14988b50a4000488a103c0680e45d664f2c4d09813600c020ec0031d4c781815a4c45a0b51d683dc2943,
0x1180600d81d9182440b9cf1d70b8e58b21d480c5b0b76ed0d219c305761f85e89b13225c98ab134012c658cc010b85380691180017908f120238f213109a26c002fd2b2264018ec00263c4789070a8a45ac5126314c259f5,
0x12e1102199f3586fa1403084c50ca380731a001e58961021902e018036076462fd2b2264018ec00263c47b851662d45d25f40632c5bab11420000f01a0391759947515a264018041d80040c13131e2d447b851220008d288,
0x8b089281444654382b81420004891a118a20508170326340d81d91873d0e0eb3962c8752bb40626c3f07517a2d85b89912eac4989a01963301d04b0109c0a315a106ae046000518254eb0830c42121588f11d0a8cb9f4,
0x44ea48398d86d46340008c1382b858c5d32e468018041d8004e82887224c03f07531a05c0c89528806e171da3c82f61a04d0990ccdf430118001e5b855fa2cc5a8ba036254508640b897c6f8e9546ac85bc1343f18e0798d,
0x4522b04722c8d71b0318805205d8508000f91a450a810d888850800268c2c0b0ee008e2d828b316a2e8478af14ca54f58e00411c20794188518e0898d8268922087487f1fccb141000144a094100118e08c13448aa5148ab,
0x80f018f808f15e29a35c693206751200701c1d23f2ec28200113a280f6448001411382b858afd32e00c020ec0027404ab852602cc5a8ba142a202aaeb142000508640b82152f8df1d2ac151c1316f18e3840f142000890a1,
0x17803ca284d7b8da1b50ab456638c6800298bd47688f120238e91972608a4590970e01fe28a228a6e093f9ee3e62f9160420fcdaca08007962840c01b03a5657ec8c0060044d09c13225cd0404282a202884f39a28400112,
0x31a2684c8973fe23c578a678675d55044179205b436a0ae1f9129410004c0cf87f80911c068113b27bcd9c4a0ea1fa2497b4501a4ff80081e0be089f144f01a039d900087cf78be05cdacd980032e23c578a6318aa8cb011,
0x45101cff88f15e7511502e0f06f4a080033f012031d93dc7fc0019711e2bc532f5318658010132885dc0798d001230a814c5ea3ac7688f6aa65c980750fc2684ba28340194068112f6520001411dc00a46148566510769d2,
0x89511e20c49224e95d08d7264001489325404106e0da8c4dc1499a089427e23c4944ee942c93200065c9809a13225c3807f3fe67e03c04450448ec86a304e09388f731a000a82031d6520001411061884214831a2684c897,
0x37c5200014100c3a8e91cb1742d85c0ed1d6ab8a98dc0907e8a08002860087580729872ca38ed08812103a0917c5040014100c3a8e90ba16c2e0a418d11e2bc533d16e475c5a0ee088818cec3f2642684c8978bc7bcd0442,
0x1e638e20002903a8e5b72168634002f5286008a400032e2684c89733f012239412907be2502e89289d141121061b8352416445e1fb07f018fc5fabf34ea710070752f45040040f05e0c208a2780f018ea89045220c31084,
0x3660017abc31dc009c23722882f876a141ee750d989732c6321f813882895120590b41bcc11b3001204d99b30002698118c87e04e20a254481642d06f304750001b31061c8351c32f11acd98004508a83c8783666cc0000d,
0x2bc3b4079d21663a97aaf61dc00826aaa178f70418621085dce20003883a8e90ba16ca806b8da5267100018c38804c0615e388000f5442366018751d26e4f445d0ed1dc578cec3f882895120590b41bdd0aed1ae3d83c277,
0x44a4c8001a055e01c65147412110209ee36600179097340abc038ca28e6410484415e104f718d000264472f22820004aa8c264504478af14c75c22039090634d989932c7104f9953cc031b918c1d44c8001c41571880980c,
0x4546f0318a60002840b81921e4c84e0ae16265c018ec0027404a9440363adbd1e428272c5b04d098821048cb182ac05080026406c0ec8c39e3ae171cb1642cc7520316c2dca098d11e4c1bac348670c1aa87e0ea6cc52093,
0x34065c0888828e7d02201a0000248804e1182840f01a039175993cb1342704c89700601000c7534006056c0415c4485340711f018f8009000a202884f39a2b80011280f018f80af14c64235c6933a0311200e0e86003686c,
0x11e0004a84e033038fa08811465c460005fa7c8ac8880500a4eb14710c030cf9550220d0f595711a0398484e000068270170427d0f7888115014cbc040086800d0005fac2c4448c3e805a0704e000254a19480042198594c,
0x10a1902e1681420012832d104270003887144304d0007922044108c0260318699328c1204983668a2300014704e5540599265624c46000034230478190427d0f7888115014cbc040086800d0005fac2c440043e856607016,
0x90555869e90160544f14b3d60fc5334168621035ae114c000408822e21717086530e16dee90c20aaa52ba591b02980008c142030a303406c7acab8a501e52de6029102215a10a100051c138482aac340581532424c4a09c,
0x28703a07886142a2028b4122628400411142448241470260300899c28c2304f0343d62840030d13429840882220e2dc690c224000728e64b4440003416861fc35a9714c000508a6026030ce14613c0d0f58a100051c13828,
0x3aa001edb472083d04a29b3a80008d3d82123f0d99cd000b416a86a3880002e0576849544a0634766cc003063be24c4a1487b0e21c48811cef68c6800212421c7148000c899507f264001e5afd6164d0ac88812e008fa1d6,
0x4b4214351c23aa000668da41c750003d8105238e684279e7803f89449c734001d53a81c02f093470734003c80fe1c1e784231a278cf00f3881702b9cd10475c76a763a8634001d52123f12a9d7000e20ea0936ec31861252,
0x31a22045197142000fa1d681d03c2204310c0648794732e50e0881301825c01007338519e514c2944c8c68343ae734758ed234dd84089368a7b04f18d000734849d47b6754498423c0734000820c68e4d58940b8940eb800,
0x65a240c68003ea240c8485124568e983814200047ad02fc1602e86236c5ed953fa01a415fdc7c7147b82088f0001a83586565492c828700ea94d2da561a223c0001a14223c120170427d1821ea110feccb3fa0340004a8a1,
0x36cfe806bfb5e91f0469ee3e60f0db0000d41ac32910654ec1d29023b2001e4b3c0071419101d0fe7b9a184139a001ec38311e1f83c24b11e000478a109a130c68830c4210df08f0005f83506b0ca6f8d485e03a9053f990,
0x23cdb0a109a130e69e631a1f83c24b11e000418621086f8f3000792cf16f00301b1419119d03a1fc381ee37b12a18449866e9520c351ca27a1b1f8414e185f9cd000734db07e0f092cdb0003b2b40bf0580c4210bda48
]
private def tok_10 : List Nat := [
0x26280c268b61426d8478008a1016241a53d4001c18be412ec0260840d6b84db00011e219e199090a2bc511d30720e8ad04c3cc634db1ea0fc1e16fa410d41ac2f1be11e000bf1d93d4001c1b717142f8db000678d0c2d18d,
0x558218ff800098104ad1ee90a218ff8001081acbf1fa000f24019ef81c1100e9593de000f533c03a164ad2d00981a1a19ef0004c5278590f85c0db0001049ec2e0592fc92832931000f2d940443bc23c759cb1642ccf501d,
0x7068250a0001d70d9078003ee8245f209000469e4bd86783fc2c87c0f6f0cb89fa220218842af55c96c719ff0007bc411fa3ff0382204503a56586bdd90a41c8290210cab0f78003d4074ffbdd79e414813d655a16471bc3,
0x11e6d8f7a241430382203703a564aa9f0007214050902aec241e08f000778f50a13fe0742604b102208fd1be8610ce1aa0f42888c5080010c2bcc82240007b81e221445225b68da4460005f0cc3ec8880038240836510800,
0xd69396805a3fe001953dd36c43882ab2766ac0711b6000cb4cc09736c1fc3ea4e3de001a1b2a7ba1f882b2249c41e2838203a6d800026056518a380c15c000a180285c6820244700e020a388f11e0020d90f7962b850800,
0x128ca0fa84c096798db0130185181c1ef3045e0359b60001c03905e3787bc0019010c7bc041ff36c25de29970d400cd49be7920761805e0cb0ccbfc350160290794b5e0f30cea14078279109051ef225b6b9f1b66d80007f,
0x126250fa84b44a25de2997006f24408653526f80ec308670d507a14442889b69031be334690da798a795009e44a001eb2210b20f0d9221000d0deebcf1052388281365ae0c873b3560389128007962b8a19de11e00a17093,
0x17a03c1c2e936c001129ff7928a00189732e8940008291c2f4ffa4e4f6168ff800678634342d0450000faa2603009a2814634ecf00580c10a1704117144e000ef08f12889800225030098d143828d0dd1280028677847c2e,
0x79e24c099470880dcac9463d002c0532b33a27913800792d0c0189732e898003cb650110219ef28e04c061822f01ad1280036c89c2604b05450cef08f44c00849a2510cbc9e1af43212144b859026030c69d779ea2ca3081,
0x1e89692e0e91ce36d551d5000d1dee24e79c24c7a8756ecdd45c0e21b2954e2000234f25ec24f006424eabc8210368e21b33660011308144e25c558aa5fa65c2204328ef6e4710420c3d1273a71368203a8db4a826c001e0,
0x14780f43c933a24c4089e6566cc0009b10cbc9e19ce90a25c2e093128564c8044026d1de784c1360004d84509851c06146074711e49b300625ccb89b000206471c4128294eab766ea2e0710d92209692e2aa1ce710000eb,
0x81d03c0c01d82250c47c8c44a75c4d9b30260300394606e0e8e20865e4f0ce72f490a25c2e05b128b7d45a500ca03c4098711e001139ff3882505584c3c0710003c949e00c3fbc844e000a384408a0dd7e95928c25c0180b,
0x33a028a3038074769129ef128608f2013098660d49be0100421817f2970cc3283c86a83cd9b6b6da8146d09b00041483b82366000d040488e01c041470887a80e9ee895125258704829fccc08d1209203a8575a626c001b6,
0x6da36a411b60006820244700e020a38443dc7aa250418926d840931388240f2198096248f7c8e63c02c053cc33a29c9880079ef74d99c4000bb5699bd3661702cc306d6bb1254330961aa1aa2341e6d8003280d426c520a9,
0x884bb620882103239ed9d5208419d03a741036c9880036c208408653526fa1843386a83cff8135e089d10a0736c001111036da89c003293307bc040102d652c2c83c676ce02b9ff000bb5699bd0266cc2c863652dadeb06a,
0x23c4408a5faf157919715c00c0214385c26c3406b0cc928520a933a915fd43f7fb212203fc03a78d9d84411e0004d93103a11c1c1a228d0e21b89b000768988a4152250ce9e487e0282604b36d03a0784482251cf1813,
0x7744dbcb5fa5644400379263c41081262130f989411a240d01ee33a1040500e2b604ccda7f7b641083382262000e2097120680f71f307812cab9be0140383219a4fecb4098072a64c40002402e7cc4a1a03dd0120289b,
0x4949243aa21120148098072a6148001ff0a40202900061af74829027468840030936c12c101e03be55c051553340dc4f2ef7a81487e8fa4b0148001535f4048db0907ba414813a33fe0018484b040798ab89c014248cd1b6,
0x366e29c69101746cc001f304055c0500e3347e93fb2936c001e5b2804805c108848a069c9880026303a07821045045e5afd2b222001bc931e2084085212e78186bdd1262500990520eca5581b621c148001a03e111e25449,
0x3c0c3449894026ca44207f49c148001a03e111e254494949243f9b60007744dafd2b222001bc931e208409b60987cc4a08d120680f819d0820280715b02666d3fbdb208419c119b0006cc4b8903406d8098072a66d80030d,
0x16050091202d61c11080063e61582015024680ff8007965542e06410a02cb419b0001480e81f81d140d1c4087e55ca78240050ba3e99d85ec10dda490ea1480048c0a44c4cdc0e81e084114115fa56444003792208db097,
0x44211c0f9a23461b62047d0b01b21f9a54930158240433a5b80a221000ced1480432e2219e07e0ea68d10bfb7f48840021c1368a58219d46f0fe20229000680f740480a8a4001562b6031140003fe170320852cc5a0ba065,
0x2af1021fa2b0000900b9f58a069d0e1ea340c104a19d46f0fe2022a001012239ea3d4000ac81d08e0e0d11558710dd108000a40601302a7d903a281a77d666c15a284422102e87a4946958240548b0123d96e2da05029000,
0x4560080222c04805e281ea67869cff95a07007cab1a301661cff800028054c39a37f6fe8ff8840ba1e922a316087fc000760e61d4c39870007fcba0643fe000ac81d03f140d19578810fd1600031e00d1515903a07e281a3,
0x7d70b8aabec8620ea19bda86a40d07b533fe002102d00a411c1c30d28c04c05c37870688d83931025b8478002b200de48810ca5b8b680b2aa5ac1303a3de1480001a14223c2908a10c7fe07021030074acc8c00663c0d000,
0x3ce02c060a06568b8003da798434ff8008a1074f541f11e8b00198f792218410813fe0e00f9552ae028478003fe8acd384b040cfcd18753fe0002e0840f45b5158003fe69c2604b3527fc000640b88f0292b92d45999600c,
0x3408d520a2b45c13025b0d67e04c3f85b2e09040023745cc243205c47814849ab92d46dd8532c0181d4aa83a7b47fda290371287820a111b42e12aa4100013025b4646e0005289433a77c0503a2aa8d4003097b87fc1d155,
0xb82351726b000f69e633f2061d43f85b2e0a10038a048e235173090c8038ff972712878340da1709513580046e92d173090c80480400e3365d01d07567e92c0008d46a674f800e0145541d34608256da281314067125800,
0x2e615d0700002803de4b09104109ed9044821902e1665a4195208006481d4e00655a4165af3604b23612080061623c0c01d2b200cc7bc910c20840a414969ac2604b61acfc0987f0b65c0478004d60e8aa80b018028b899d,
0x687acab88d41c85d2088251ad100a084648838003c9682f6035909512f6c31a410002003fb4442e0010732c02803d20bc9612208213db2084010d10a4b0194399c041c00040bc9682f607e06a21285d072d07b633c31a56,
0x10c04dda1976441044c07029491006812140674ad08d09acb583083210f69070008a1149a4c548b1158cd800796bf44409913023c010042b28391601d07050e2819b05469c4780012c4482402328e7580980c10c670aa8a0,
0x1da87041b881682dc5ca101ce3a1380b700065d910991301c03ab2a488920098a014af34159504d602df8b06656134348832b45e9ee1bf1fc3d4873f24acec00b9cb1669dc001782fe19535800234f60cd817282bd595343
]
private def tok_11 : List Nat := [
0x3b6439290f21ec810df80023466c0b941654d0dda0484ee001070b7282bd595086026ed0cbb22056260380752a09105021001a048bd15a0ca1a826b2b7b440c8421f40e358758f34a2838001a04ee8400002402f140cd9a7,
0x4ee6fcf501101a05ca69415ea1201c88628c7a19100b13e2803ab2b2f41a4df8003406fc0b81f8a068c3987530c6fc001415ea52995086026ed0cbb220900ac1c8980e01d48fbdd28651849905016cac348832f46fcbf03c,
0x1a020ce95a11a13596a1c106170d627700051ded90941c000df86b0fe5f0df80037e8393b87e0f0c88c30863d47580b9bf0002dca0af5654219da1976442603f0707b0d0c2094a02456826b06016420bc3da0d48380020e,
0x2949e01584123ef75a33cf12824c268132b4cac8700b7b85190e0353726e4003b428ef3d9600c08403cce15a33a28046a0e68ee25c421c18c434742704f00008d3d868690ccd8a003250d3b87c0c66ed3b80041c104a5011,
0x7b6675c410411a881a38c61d039d0e2704e0000a6b2b07202ca3277000f61a184176851d0700c140670dc80016e5057a88632ef204c0704ee208408753727a80880d032674a188d01056826b0691c02d8f32d1402dc001a0,
0x2e07e281ea336690d391a1da1d8c3875438e205c8b44d89b8819a40005057a88632e2608f81129a1201cb433d02045027723e000d014a372205380a012647dda1473380308f80009047c8f8004ee04de7b2c08210807a0e,
0x51a02ca3039768708ce04d140d148f800234f60e619b058134a19bb85c022181a02950cc2103c3c024e1aa0e41e0e4a300b61e9dd02a0a1b49e00010521c9653b80016ef203fa700002083e0632346eccd81937200011824,
0x33ea307706210820d1e32c7102500a0ed61247c003ca16e2204519750e05e281ea340290cb3fa87efee201a316e0018400337e6e48f82402f140f51a74562dcd20b70005057a88632e2613811f0d62103f97d5a01693c081,
0x16e0080211f110228cb8b700047c120178a07a8cd9a75183b88d06210820dc40ed37e5698482303e68c2c1870e602cab0392b604d85090156c4c8f800028054bb9bf000504eb14310c0ac1601932e51e281ea33669c4c013,
0x6810808146e5688f8131652382e03a2e252405a700002c80581028c6741d08d3fef705900060c5c59583a0b224d380eb396dd4590b20009ddd92564269c0003284208400032a65802c0814633a0e846c8e3fef708f800,
0x47644049bb06564148710843cec47227e0008dc2689f3de9113f0002b4020d027a10c65d3c0984f0000c81ce1269e8003c84201c1a11c31280e8efa78000f24c788632ef204c0750fc9c0038082b48dc408696505f841a70,
0xca0e8b7146016a08002804f4219e40b21640000980c6585180783a33a7fc52bdc5000013d0b22e25c16800b01e1c0ce96b11a195a10b20001642b9cc16447c59000650ca809a7e2b49e0040623409e8431974202608d3d8,
0x5264b495bbe58c4ec95800590b1c9ca930007d9060f25000014901d4e0568041a05009e0dc8b2164001942784f0002281a7524000ad2780106813d0867901f8383423862501d1df4f0000cbaf210ca44000640b86ad681ac,
0x2b49f8041a01269e8433c80fc469ec3433566eccd8410af1462a4568b04448b03a28c46d098cd4ac4390f28017e444003b221c8786c8e21c62fd400c93f69607912b6a446c003067b44208b00082e45893111236f0488800,
0xca03587f2f84440011b4e02c826237686204348766505f12417a0e41f806a44420274590002b4020930b2438a091e32a02651c888b200049840c6f0f64980032865420c09a7824c0000e847070688a343886e46c00270,
0xf31ed00b2064ec09b0a01e42145bd87902f49d80024c680f50083f45c02d9bc7910c0434335e90d48420f40e4ec0015a010681159260185181d12b1021ece612d0007fde63dc020294ce92b0009e8433c80fe16cb8126,
0x2226e49301d071074cd94683e4680580c840204b88b20004b42604d3c04ec408850f6f248d3d837666e1843386a83c93013212c3d2e1083f082860926000498d000801a3fcbf1fa0ccca4c23a44ae28036a2273c8286b126,
0x46e47ca39261041f9953d726041d2dbb01ca37c74a2023e0000980c00eca88f946340a09e703a12877c8f80024c0e9a33cc3be104059f112824d84b290104acf7a6b504498001460160299599d140234f3926000a444c0b2,
0x86a72507c892760003f0bd17a00096b283722f53d85c0b47289d8000d62103f9c125a0008d91f23e000408690ecca0bd0720145e09300023e2604f9da32a028ce88d3c813026bcf7ba6f8d490520f0c10343341f0d48f800,
0x2760004107e0f06183c000026031960102e8a2c3a93023e000a08ae2870b85900390af244312623e2f49d81d08e0e20e9ea61451a0f813017080b73931640009dbd72601302699b3c0c299f9bc20e2621838a78b0cc6c865,
0x7f478908270026238c2a340b87240009813e788cabf27e278800210026411963b12069c0001906525ed958860e019405a102d6171080002a00ac131c12762604f9973c42184a18939200055899158794e080047847c49bcd,
0x79a0aca7b531d69c000081106ca10180039200c7618f10c2389807e0ea68dfdbfa33a235849e270e8f049a107d63adf620640632c663b2392000ba11f21ccadd910d420000ad078392fac75bec7a46e9a98941261d4d1bfb,
0x286b680ba1c524724000b204805d494503d466d0e1a023480ce49314562c8001c908e0e00f9a23470e02c0750e71021b96e87e674529e23ce2804ea700063b0af3a902640cac26c0563aca79c90001e0cb89979ef7409905,
0x3d468cd04401490fccb27a0009c0e4a3785c7913d1a01288f0ed42f8610c8e48003d40200baec5e4b4c4685c0b09213d00013e29cca9960149e00014104805cf21ea1566813800046e790e48193d4a48d021c1288f0e4800,
0xc70bc0ec307ae4c0e3b3f8660f21aa0f404290469a000eca450195016ae07c30f0da945cf9071b08147c00032c3ed01380408331010004f49c0e486a0ceca0429cc09813576bdd20a41db237a70c334e480003a46c0fc50,
0x3c85be171c91288f0ed42f8610c8b78003407a80380802e51d7908d32c028ae83a68c7c4209c90005bc4a1a03d405c0c1432de0011e2f74380654916f000724358680ccca0b785c0b673026024054134a09435e4784ddc2e,
0x8e0e08d81f8a07a9491a23470e02c47d86e5b8ab01417a00059088114f14cb8034f03e1c88652de1ad942020480a8269437982f405b3f28c0e05900039205c0c01d3b450cf209417a931010003d4a49159c90009e938237,
0xf45b8058142ac5bc0048c2b40640a1ea5241743d16e2de0001202a2863e0000bd1f00748d81f8a068e3d8bd001230ad01902b1414947b10a68cc2bfb7f43e0000bd9185681581902a6fd490620c818526b2a3822f40001d,
0x45c170293980a40020da8814243de5afd616144441136822c80008f16e2c8010041f02f4b79a203b1423d9a303e2b8a188f001230968198a066d4947b1dc174429a375cfec5d0b37f4998bd069344000b781d0707a94905d,
0x420642204328250ca381301801d951463386804f8a03b02185b8851022f4528943be0741a1ec0a4001a11e51102f40034510418cd5a3c0b825095bce16e001e5afd6162204c89803007510a0d0064984118f10c92cd0235,
0x45cc251580802450ca98221f00011a88d3407c0cec4789402a249554980e81b85b68aa10500f80001487c3cb5fac2c5b88813207440a0d0a400010819088504a194702601de784c0845287c0005fac2c4c89846e2dc00052,
0x28e04c06007338518d009f1407604316f344075e3834794444f60841022345e8bd000894efa2b1022505e9a2000d15ed3cc100cfde3c7c0f0a44840887b05bc003cb5fac2c440991300600e95925a00de498f24c208430f8
]
private def tok_12 : List Nat := [
0xf2d7eb0b1022200ebc92b200cb78001f00840c844086504a19470260300399c13e280ec16f10c3e0003cb5fac2c440991300742595979800c05bc931e5544108606ecfda285b0fe281420f80003e01081908810ca0943,
0xa42f47c16f0420642204328250ca381301801cce1a013e280ec086344075e3c7c2944454884210222187bd82901480022510268801bc95a62205205b3c6658983d78850fe0b0fb882950d1000522f20440807b0f25071a2,
0x7d8791f598911a659fd43f7f7100d184e0000685908f81d03e31c118281480100417a0740b141286a440c888130f2c9a11209c7582288628e2300601128c0d81a1eb2ae23407bcc296214408296840680048c2b20645e800,
0x524fac7c01f3471ec2c47d2da2c83588f034000570951f00002c0752dc5b40586226a8e85900011846c2381f5da68c09c402b10fc4780050e4600f86234659c2c08c000bde1742f666f48cd8eb0a4000ed01905903a0dc50,
0x452220cd91a236002102d37865a04300f32e6744430423466c7c000376872129cc0490821142411e001e5b052c62284582e6160c8d4881234cf0cd85200006843889116bf5e2997006010273c781d06e281ea0a40b015bec,
0x1dafc81ab897e26a4ca833130e21ed0e72de000cbb0712e260a09ff064c2076b881d039dd9146000e1dc48b82820007c08f058a48428836503e00008911665c8d80034023c163ec524fad0e0f82362291511a3363e000197,
0x1488d9a01f01e0b784d058092104227870904342532e6b04b8810d2ca0992b90a40014921c4065bcd185888061c3ac3f0166e9e419d7d82184eb047d6655888981268d0b78007f6fe8ceb0414a290cd94610c274c79e7,
0x84a80800292392211941e3000148889c9344218f20242c678c149a2001081e19e400058c1703c2c404cc8224126780f1800234940cd9da000f218285b09a0b012422359092129a2000fea1fbfb88068cb78000640ccd48f8,
0x524835073ec7d6624469f311c8911e1c91081e8c42250004d44fa787e279df9224000775e23d23363ad070000c81843118841a000d019d14868801bc961063c190f810c78c1520204068c3a93067666cd1000841088d6424,
0x45221c45a0e0540b0149650a4000d019d24c291e4a2900046c291a033a444528a4456204ed052000a4a3d88510660d1280034421c4488b23665801a2541c0a8160292ca688001dd41c66e178ec85cdd4a20b5048e1507000,
0x12e6900002409a809150006160c819838404781869e804024c0989e346cb5430753fed25d53b3170391c520e0003e18430b3e869026a02348000f1b041f066d8430b1da691c4b885ea5287408e05cf74d100034489429003,
0x310001e93c46663accd9a4000680ce9e31483e1841a200046cd019d14a290d1225348f2d9402c11e1a83b17a11e000428813b4690001a23480a81630b344000d21114567683c22a6160c81c20204068cc380b5fe274cba0e,
0x543e10122a26207d158823468383a88e49c4c40029241a68843889116658d23ec7d66258b08d31029d1d1c9056230190f8350200460001185303a81f346230003cb3923e0b014c03e724003c93ea1951208e4788ac42188,
0x2880900f9a32c01b4190385f6b8c058520002309888711222ccb1a2454690c442f41a29053c2e6066241703c11a68cb00321f07864208e49c2300002a0580a4b29a2000be8d242e85e620001a033a294523c931ec2043032,
0x658f3e3c46f37202c171742f667032065140f7086901762ec9b00e1118000d014a05c899eebcf3c01d48289460e518872544408786c88c00103a0dc5083a7aa0f96f0a423c0188c44a8a4d1087112690c41967230bc53c2e,
0xe09c84c89811823c0880d33a23583812010ca9961b90b25a967864684f703290d202ec9328c1118000d014a05c899eebcf3c01d43c01312824d83b2b0204380597b7b89ac3285c2d623c0008c022034ce88d60e0200932a,
0x32a0d45032b63619498b736ff1d875910190ec51010311e0007d0fb1fa961ba8eb262000f00b111c2b18498c026030af9353be8d01a85c0b282da03dc8f03f82d8f56bed794788f000c2de501712a5317a88632ef204407f,
0x6a238dc06479cf70080fe31cf50521c9000caccc010310000cb20b1480d498b0d3d204c501842f66303588d7ba6608390e70e5180008e158638c600b026578988005f4f244108f05c594f8007010c24580a53be6580515d,
0xd0f748390570add50f0c82620009880a32a2811a18811c04d86931000659058a406a4c5869e9026a1450068330f759b10e0c8f70988008f11bc41146014654501c9162c340998c656234081dc2ba0d4a300031004cafb0d,
0x26234c61dc000659058a411a0d4f818905c01cf498c14076800146014038cabce140190cc3c400e518001964162901a9f028c0b8a300011c2b0c498c00e7240030d3d204c090a03305180016505c5183e0592622c586a85,
0xe64c1eba1e20cdcdbfa5c190230003d447c87832a240008383e0592e0c6d959fa4781917606543cdcdbfc761902d52e20e0003e87d8fd436dd52c0b543c0023c46f7a82087d0fb636cad0db750ca3f45aa5841c001869ed,
0xea960bd8653b400103a1f712318a3000762ea472131000445912260fc1c195a6b01623c0008c10e2244591b3ba00d4381779623d3c1df262724a31da014038ca95d1400d4ee02e3e02910701300ef10ca0640c6bb112075,
0xea414bd1463b23b50700033e528171e012824d0f08f41c6e407b2b11e0000993279e6e44207f79cf719190d7624c484b8a43c000479b96567684207f3f4f7086bb1262ea5c50e241c001e7bdd44c414a30ed210ec4988dd,
0x10c65c4427211c2604781101a534ce839090234f40a041c6e488b226861f84600065602d072241081ac3f9fa7b8d08bd90d2021cc98ba94b0e285c20e000f3dee81220af38a305c210b449887044800088932644f75a19da,
0x2ca7c05219601c028ae82779af6c8210020c8651280079220907309448594f80a532c028ae82779a04c0399341c0001702861af3409a2400023d8519305c020b2a0e00004c093cd2ca0a047800118f1e3e016236bd585bca,
0x5dcbc4fd0624788b80001201064d1580005c0a1869b3026280ca9e90160297796006a8a40020e1627cc471c9312630b2c2e0180a21813545a1702cb473982091280041c8943e0820c67308c0844784d453b0201483800224,
0x4521f0410637927308c0a91087c11e02e4f0710460001622b0f9a4b0008a4549f005c0a1868135dc8b8501c40d61fd42b3b452000ca9e90160297796006a8b8002292ca7c115b09160294cb00a2ba09d1701300e64d14800,
0x79605c0c89529846c88bca5ea20c3507210cc68be1781100313908e2648a43f3426862341719d294035148002d45f82b8124905284682e7b8f74872290002144087b3988940008c0330c9e5b0b10e2244591b00674112a4b,
0x14e620ee0004cac2de53083e805c268035ea65c4c3cc68af6807903210675ec20743e2345a0c61ac998170482947bde42520fe1d63748e30a38c8121943e000f33467149703f8e475499800087236781438254ca00046225,
0x32c998002880a24619a0554cc00132830118a2087bc961600c8d88c00078043b0b794c20878170068a422043768534f300c022670cf892128d1d3280011621985af502e87c0021f11065c01a8702e08012b0d4167b4ee013,
0x2ba02d1700051013c8c16a0a6994003c9510e451482205ec3409a2e06e0a0f41651468ade615d0168ac002ee45c28da333f0fe8b8002664ca23018225452f2c8788c000220cb9d050e05de5b0b10e9991482f3be4d45380a,
0x11246c019d050e8ad0722510a2043d82205e4617630d026995170b04e0e35c78e51d2da84600021c41d3bb6a70a2e9380007b8d008707f7ba8b80022e0600b9071f01528380030d0269951482f45c0dc141e92ca28c093cc
]
private def tok_13 : List Nat := [
0x20469ec1bb210e3c609f886d0d619c3085c5441e14a3fc3fc7280017c3052c8c10002c207844822ed0a6bcf0180443f99c33e2484a34549c27c580003b87d049892130681e634602202cfd19c0242c00008c032f2d85887,
0x18204ce3d8124425ed8b00007d04c0f2026030729791ca000bf16a1ca048a503c1e42043d91a7b06ed3bb8f210368a2a0585d0da184358663c8001782f8444058577ba514bd90521c76d290f21ec81079000264c3c4087b,
0x792661c88a03660bda333f3f416cb808c00078417a7f6367703486a2303940011b32ec2de508821e05c0c84d6102c01802e3e85284c01101a534243c83be7c4499dc0d45a8bd857160000f01e61601a8390e5088ed0a6932,
0x474200728004cc2c01822951043de587c8de2c0001e010ec2de530821e05c01a2905e110f33b429a4c80888233ed084a0b0000230580033a0a1c0b825040f2d85b0d3da82c438890260293299526a394d102901c7c0520a5,
0x2e6020a699f12675c4c2a22902c0003222221f9a18b00002c00cbcb6161f04106310e2248d8033a0a1c8c3c91e414d1482261a3942a8000aa14d1b0530008a4178e50d42151b2ec0fe9c1ee8e50004d45380a32c3c800346,
0x561208784d3e8f20f78983721f9833d8016458bc06a0aa000580033a0a1c0b820796c2cf687c10418c438897923c8521f005277cdd82f1600008d997616f2844017032135841e01601f0410637b0d0cd59bb1001ad5a844,
0x1546200995e04ef6c822117062c0002fa3bc9fc471884681704abb17663a46d8e742c2c00010420c3d10309500046ccbb0b1102644b8176107d0cf844022534460001181545803005c094a50952980448d99729ac2de5088,
0x11c8d027800792a21c88b081e0be088a367e77de63da0ea02c818e50400a5059f0154621a281306e57851800612435c4b872823652a0e50004d45180b0180297796006e080f38a30008a41020b0146549a8b03440a4e49f0,
0x1d8a0458000330d14478272bc23c0004f04082c051951606881480e3e02a8cc0132bc09ded90420c4010c84f0007753f88e3126304a813160204429185da900358b00008d1d885c7663a46d8e742c2c00022944a7cd2584f,
0x47a90087057160958bd8fe11e0019fbcc7b402c8199511e2b0549f0050bb83f870160394a51692d81943aba32d6950810d18dc23c0005c0aee9d2a0db294001768754a83f4688db2f6948328640b8e8dce1742d63cc72800,
0x266509e11190005a53087019c99ca6000230bb47286b1088fc7280068af6c409061caf5c9180011e080d10294167c0070aa33023c0012322a4915e1150004617687f1ca00132c1111e204429187b8bb1a007f0e01a97696a,
0x1e413e0782f3be45447813018578ca8272462b0548b03e00a472a887230459fbcc7b41d481a5429436c7ebdc70e1905d9062981948a07f0e05d0b580709e0013396d1c6338039742324a5f011423c4715f914000f7ddb919,
0xe20a4580830b8f30b600b09e001ee2ec4e07fc3523d62c2c07ac6e7383487bb862d83402ba56160000cc18c024238d11654700a04007161cd6cb605c7b89c086b6b71ce18710a30008a4dd9a2052048f819815423c000a3,
0xa4000890af31804c0615e2a66541389d3d608184b470281902e1680a40002901b43e154460033a0a1c0bbcb61621c448b109e0c0170252ca7cce484f00013c3e0820c6f248c0e50a63c80988f05e77c518ac1528e0f8080,
0x3e0d4079632a4ba57802842e1540034268220c3205c2265a08900b01ed38ca99613c154003c97221482900002e09010c1b8a05bccb09d32a79df8bf20a6001e58960ac2082902e04a08cb19f261224c0718c32c0304e995,
0x75829bcb12c1484608f144274c61eb32c04c0602001e57c2a835104d09a0883108bc02900032a031f898c15ec34f491214cfc94408f0000b8119f22c624c0898c1180002ab910ac4485798c0260300895f32a274f5996,
0xf61a09091f8f6dc62a10c633c89c1a4ac20120855000f24a9b910ac20813c1a7b6d15a223e20827c358653e8bc207c114a895c7e8dd4b614c000520360cc50c0e8a1074b7c1f32c7904e85332a031f898c7e42bcf4852,
0xa67580f81704306e2816f3d46584e8a832a6380581f000f2c0f81f00006c50c0e8a05bcf519613a2a0ca98e01614c001d612c7c81708f144274c61eb32c04c0601f7f5060afbfb8320d42980f2a809c2ab915e0ba50b81f,
0xea1c0bc865118165691004b08688508c000d792ba591b02300028d6581fc2a80014024cc999202a02ccd0530004484c8973e867cf940e81e0be23c4a02d046249444949241487f6120540a2f00a4000cb88a10c62429094,
0x4009a4740c24a4158000533e903a0783005f0457825010815400099130cb19187f0a6001e48810ac2082903005c08c241f43e42644c05379ad15edb440260308214906a1540a08c0c8170b30655a44012c21a21414800324,
0x5c08c3f9f2126cac3e0632d01702b8a320aeca370d211e0012ca541b62f06c25b3fa430518003e903a0782f02d0456aa500b823c000550f6214350724849405009922408c243cd0c6a24b30800ae5d07e2544ac304708cc,
0x4b62a6284510f914d969f41402a4002501822645011265a0c0170480c65d02ba5f11e385c60e8184948548004b31e46c0e843423c0005602a23c3d8850d4c90bf07f0c65982b9721f89512b1050ac00047899130448c9323,
0xc82112d905218e2c730b10600b8241f43e4e304c8934762a40011244c2656f2ad162001920700fec792d90c7164407307c4a026450112718120580001521902e0842e81d12c2de1fe898170235a42a4003426481c03fb1e,
0x3e8281edb8c0f818c2a8850d41c8b4a892f215c3f90b2e49487e0c24ac9a4678550001540a00f2102a42e0845a45d03a055000c903807f4b65d0608e80ae97d290c21520002b00b02803c840a910a1a8391790ac000548b0,
0x2140fcce25a140cb48208c118001c438b220330003d95142c4118481606d02c8b00004482b09701a67c58800060ad8fa0731307154183f1600008916212e0f0f9056000f61a08560260300890933e25c8919c0600b811848,
0x5ac2604985b32496c850b00002644b9f433e7ca0702f01a0a41e016506b9ca29eb06e02c4f2ff160000460640b85a0b300b01e42832a5a4b03752d86b0d0ad8af9620682300028a1602c41802e0467d04c8980a6a0c05814,
0x10418da0a3b62e1fc290000a415429000132240fa1d681c05846000836a2028b41226144000551022086608c026054860b00c8170b41662141952d86b0d0ad88909912e9282a800514c91968751604481802e046120fa1f2,
0x2a280728830d4f38bc04d0165142a8001601218804d29cf68840e5000c1c8b04d160001a18993e903a0782f033044f32500aa001e589660a1442908c2240c0170230907d0f9098128294c91eb0160d0a4aff2b828008bcd,
0x26f35739183c025d268703ccc75e709e078ce88c00012424d8ea4d0bc460000f26120548a0303e866c0b819288454001536140644cc0e3e84500002405851079000792f61a087f0e0154181f43362644c0170324c922013,
0x9a2819580b01e9acbc1da3b24600010c76016dc99712149692c0dc238001951320b6f6567a8309aa2830a4d1264648525a4b0370621464124640032b2dc0448c80081c084178440326d4a285b016050079be2f4c7cc2865,
0x514464001180d25e9fd00d01e67c4b9190260555c97e0b620deebd92184600032a26416d2316a0186713589e0dcc3c1796f38aff2444018069512a9042320008c1f4132260cd8170327808c8131344408e3d90fe1c1a3244,
0xd25e80680f33e52cc904d1264640981579ac1c24055000ca89905b7b26c54507a2320008c81302a4703f870488281e68e5090e2183a8309a394003d951ca0c8605b09a96dd80e7220e248e0006544c82dbd9362a0c3d04d
]
private def tok_14 : List Nat := [
0x1fe251ea855000470301b25a40d4068ff5f0f544a11c0005c5e6910210121d825a20a3886e2192380004c8903e875810919000d0523075230000468a53ac67c0b8213d4394000550fc1d48a9180600b8fa09913066c0b8e5,
0x286719209242e524001f413066c0c91c23cf643f85364805091800506a282691e0001902e2cf238001910551ca4603f870232ca92424402615c3abc97b02981802e3e8260cd8a002e065679b02381a8b51780c002d69192,
0x220660895128a4712800b0289383f075138b58bd85b0ca6f92505e63cb94490345f248c00123060f3ca49230007d091898336cb00c814238f388f04d710f688412300005c1099b3e85340012381c0bc2201928a7808e00b,
0x600bc220198225148e00f79cc90a48994a01f83aae75ac0f02d8a320a40d2d91e000268531e02101f92d3cd2203886e09355c524001f413066c0c91c79c47826b8828af688411e00048c4c8973e867e0740f0600bc2200d,
0x220930cf87501a3fd902af4b02806b2a5134002071f433648c0019e23c03c0699f1286504c1f481c0c00c9e023c0008a144060064fa19b23c0008a91e102215a0b420d41c81604d28a02c0a17922a0009181302a47a0740f,
0x1e53826af1090f217c894310d04af1fa13400032875672f18380355c8620003d85bc440842af4b6430af000506f69c410829c0019597128ac8cc90930ae16c2c84d8de28c3290567296dd146e1a228c000a63c026832894,
0x450181f413214cc98146123944a2aa33c67d578fa1340002a94d22a3948c91e026054918192884704d40f0600bc2241114c780a2881104250a494e2fc26032a490aa000fa1b91305f84d0810d4d044d0001340b85180b,
0xc8210df8a30002644c11205c094f928a1261711a0550001482ac1b21e148000552343b9463881da2e85b0f21342043b0690e45e13897a4e63d82a800134055848e5232aa86baaf128be80cc0e8a069cfa0840c42611e09a,
0x3e8096079128222bd8a89c0b82d8000a31287c81730a2a6264578290507d1a23cd7b703c179048222983205c1085dcb310a0cadb52c0dd1460012c90b1ce3a17525b0fe298000553e80c18515312e2bcf9029050a2984b44,
0x3e87c8b189801a0445b00b028a2de70640b8c44b309362a209ec3412103fc35a5b2184150d0b6000644c589316c001e498a1043305181302a2d84a1f205c4484c8af3e8f3417837050a0ca90a80167acae8201460002ab09,
0xe21b1900b60002d84c89715e7d0f940f0600be088f60260544e05c62a209a09e60520a18809c0003d8148562a403c7b0001e41902e1662d002c0a00f2be0dd880116261d0331741ec00145342198208790002240c017025,
0x6e85c8f0cc5e2d11ed8a6208478000820c61c5ec17421015d2d8c14be470740c24a44780038b7183988e0005e05510b82822a0004c8982240b8f9163128294068113167ac0581429c0d57f8a216c1902e3111ec001752e4,
0x2184707b0002be0dc8f0820caf358981123c001ec3412101acba0744b0c4c7f91e000478098155d45101b8282a402c0794e16c2a05b00042ef34413d8682470860a68dcdb4691440004780a2e922a478002ea22a02c0795f,
0x14618de6bdb21228c001662e615c2d9741f8958678e84d2948610a300028c4e0f604a080891eb1322a0fa02f29cf304e0001ec7d20783005f0448909715e7c85b0640b8598b400b01e47809b15104f61a09080d67992d828,
0x31cabc058d7332aa84e821000f2c4b12302c2704087b10af25ec3410d41c87b11214625c5781302aa5cf917e2f2200319bd050470860f98dc2700003004a7307b0002242644b8af3e87c8178a306e0a0af95201628c0011c,
0x2a052a4c33227451800336d259e0811f0d288198779868c291a73ea21054245138000150204041480005210c75810c1b0a205de58210002700b824042536281ea3e869c7728c1322603108471020d1e0ed1746fd84894,
0x4fa28c0034969440c890000548a8860007962708d0ee0f0204d40f802a2102e8640f4694143c414625c49a1875e9f5a98c402a000cfa3110c28c001a7054149809a32a21d4c3873026054058a365ac90578a23c066449815,
0x3413c0100423607c440210360c8198a181d1420e9ea2df07c0a8a323c468408760d25e80a8003362719e0760d25e88f0001f0430d38840ba1e8b70a302825c8911a1dc1e0d402b3c0250499f5612ebc4c0ed7b4e28818dd,
0x13c2a10122a53c940f18973cc90c119ef0420000d3487e4fc4108635b65a01605c34e084002712fe1ac301774a641410800796c2c0100403e0c41f15703e001a51121a437dc58e70349482e0622d007c000700bc5d40d000,
0xf2d858ee7162e85a8b35282198283d08c55c1882d3506983c0630f2978d4c200460840019b692cf40f849094d28891a81a432c6fbcc042010ce9a013ca784baa820a671f8c377e50e1a401f0001e0108027d6674d03ec,
0x33ec1c529440005d4b44200ae08cd19640764780019d3404780584f0e0c88c309d0e8654ba0970268ed8609309e00027b1d304f6809903618f585004f000f300d04f23c0001622a146000ce9a022227921b1d1540318604f,
0x188375378b3000674d00a5154c30099740e8694b582e0e07944b99c75a279ed1034da2d1c60dd1c89f0a20001262a91d8aa00013cdf9440e0c88c307463e5d04e813332654528976208ec4984f0005fd8e874346c7c1e89d,
0xc46a4278027d63acce9a07d8294553566a6c308238c72039c2780023c02c2785c2ce3b4a20ee37e2cc5538c28ac40099042e8f5936874188694b582e0e07053e3ad1c813c000941568eca280033e664430a2736e3059aaf,
0x348c61f63eb0460023ac0e8371420e9ea2df07c0fa8c09e00c020ec31ec2cd0086092128519a834e78c311a90462083f3a816a9b1370df03e0005530c026030c09760e0fadebbec04680811800042124251a80f028cd3884,
0x7d8689f59a762c2ccb38750ca68cd283b03e0002e05779668c2483b07a7c45980003e21c4488b2371740180481d06e2841d3d507c279a4046fb0d13eb34ec58329a51640ecd181f000836179a785c68851af72ca0b427800,
0x1daeb44d8865166400989b00026cf11ff70ee407209b000ca809a90320ec04310e70ee40720b3000430d104b404b6d1600b05a570b183809e0000f888115174cbc0e8371420e9ea2de00c0241f32c290539a010e13d1d1a4,
0xc82483e2ae2cc000ae2180a8292db2ae02c1695c2c60e05700034e2b84205d49e59ccd8ed1dceac570001f06fcd495a08e2b80019d340294279a73c63e055221092128d491e3ca11c0591212e568a823b15c2cc2e167,
0x2ac098a7b530763150c89b00046cce9a009e834d390c0a4f2cab86305a6a0b184609e00027beb85cfb2189a48670d507b566a637c818d2196f304f29e12eaa08299c7e30ddf94387a613c0009b09e1e0f19a81f01291084f,
0x34063c52886136fae173ec86269219c3541ed59a98df20634865bcc13ca784baa820a671f8c377e50e1e989b00026c8604c054148d4adb34655e4200b05a6f0ae038136000f18f835211cf999b3c43b1ed3cc70e02c819ff,
0xa46a03c0ae0c61802f9a52fe0b41d80c2b013c0004a08c100b185200013c0189b41b0bcd3c2e2181301505235280a129572a20b4099a67270861184f00026c4388911669011bec054facd3b160ca6945903b34626c0019d,
0x6a63ac5707e0ea9506db871762c8381702da2543294c1f0000b59690ca2c8003252d87bc57000286b5de22db12802c4d85c0ae6e0101f30be2604d8002ce194b596d0e026c003ce25617c0041d3d45be0f8b309e0080211b,
0x176408ba30d4d033871912284f888e933242afc7c000780ef4961120004808146e204001929673de4b42e1813000487c00034025c4d90c1f0130df30d1001fc2d9201360011a894130ccc860003e6261ed3cc0be40c0585c
]
private def tok_15 : List Nat := [
0x2e026c0015b0807c0861f379c2602e3da79840c05b5315c3cc3f3602d419481000286b5de22db0163e02602037c6e2420f80003e03f0750ca6e01d9f012e430499f3130f682fb45206171a9b60188315c38ec4a83ec6d0d1,
0x6804b902098c348f03b04052c0590c23a2619d9c40b6430004463da0285290c23a261271c40b64780033f46e16c8e80015c2c89005e2180007c09846a17c810003ba7cc4a0f80006e84d8f801001c8104c37c2003f85b,
0x64b118f780e300484000ae24225d86ab92401ac5b9c4266000f844a0771262300e242261249b60ea7119c09013c668908007b4f319f9031fa1d5af121000408f80400771180500e79c56c480133389fda2bdb130411eb11e,
0x12a531d78e719ce1d3a0bb12a0002781b03a0600f45d6642b6463cb11200cc788613618d0e10c88e4782611d016030053cc5df118ce898080080469dd3e050c4980865a13c0013324225c8e8986767102d91d0007c09083b,
0x800ee2300a01c2b8ad813136260f989011a6723d3db208419c10b7000f69e633f3bed147e875124f50cd08d136000d009712a13186a850d02dce20950004087c0641306f19abda7988d44980b15c2c83a9ef2e05b432ad7,
0x1306f19abda7988d44980b68a2b83a8bb1d836c340d11aa5c07e9064aa2dc002d72d401c6d8001a25c0900072e8354001ef1a2354722531a20012a8da1b63448925327e38ddf3bc2583440038770a3a4760001d8b005d800,
0x9836c570d11aa2604830d388a143404f00002c061711b6000570d1130354f809761a711428681aa0002003b88c038cd27f79af6c821067043540009b3e025d86b4650a1a0688000800ee2309b01c26c000b73e04087c064,
0x16e001e73dc3841945b8101fcba17783b026f50ce09e16e0022319d0762797419c21a04c871476da0885b8007302b8328b22da7bc590003bed144989500013e2801b03a0600f45d6642b6463cb11200cc787c0b22184a8b7,
0x12e2c80580c014f317799d08a0dc4f1e9164000aa83712a2605905c16e2344a19d19004d77947020089789ed0402c80019361a088a39d56ea3ed4ca984443200024e4a01d42d8b7098c35ee81320a41de6ba770a24c6429a,
0x120244f844a0771262324901c6684f0b77a81d42b8ae1220007d8fa70aab12c0df16e0004d99d01c2dc260222b650c0389b000c34f681328e56c100b70002344f19a3380484d8003bed144a8923e026d92b1c3de254001a0,
0x3e000f882d5fa1382700009f03a0781b03a0600f45d66504456c8c7962240198f10c24431882378200389be044114a38130186042780016511c4880b018029e62ef33a1141b84013c7c0f4897122000aa83712a2604d897,
0x2aa13c1b84f0002eccd81b122130e53dc25a15cc08134ee5ed2b0fe12a00186a7750ce35c7a591d2244002e068e04c2630d09e0000f8a109e2204545d32f03a281ea2de0105999614829cd008709c118239a83522003ca4c,
0x1427bc3509530013cd01f001004807040076ae8a880e0000300516a2fc674bd88d0ae90928130680278470910982540031c2d86002789f4a02404a1dd81c06caa8375c07080984c61a13c001df124251202501322560701b,
0x84a9fd67bdb1e8411a9840000f2c3d88110a038090046162840c02a81ca48070006641020d812000038430121421000180431e038003322b3038169ea2c61000030b8ea0124640e8360b4f51630240018280300863d85b25,
0x49e1843d19b2e83b9483ae12a000278863c8090d38851061dd231833465e84e8020761a4a91a50161843d1991545d1e681309e000cf99712e100121a71f021441877130918c1b0614a0518384f0010816b4220260321219c,
0x1a0958200003407c00403b2f31180504f0005bcce88d4a0908cd89e1761000000e03c12a0741b8a1074b79ea83e25427803008498ce9a031ec94528834a0a48470240800380002c7d869df58851061dcc19a32f40ec349a5,
0x4c684080000810380dc5d36eb5c4004f28a2a84ba5064cc9c4c013020115ee89120ea41c2810000c38a381004511917020020000dd08008006e2ead709e5144ba5064cc9c4c0bb1229dc2646e7b83d5a98f71a45b104057,
0xf2180cd9851dca41d700e000a48121e484108a124253486e9678800fc1c40142e33a6821888d1550cd2824286a238cd89e41ed6da9b4b2d82f876bad026001e58120f6204428630060118598f64a2844306a0e404015018,
0x8658520a7340138438030000384388911646e2eb910060120741b8a05bcf502332c83617a9285c688c49df3ba2349a89f86e90a1c0030000380801e09503a0dc5083a5bcf541f12a04c428830ee60cd197a0761a4d2a4f,
0x696d4cb61692d62f87686675a028001576020b5818a51489412119b13c281ad95c070580020ee236e2dc611c1c0eb10aa1a1b0010000030621241f1595fa55c02089014c2caa83a00600001888115174cbc0e837140b79ea,
0x8a1074f53e484f07ceb3d11383a80500002a07c0181c07a11a0741b8a1074f51a32df07c3b86d0eca480503109255c018000080b0121e484108a12425348b3c4380285c680cec3114a29049c334a090a1a99b11c27907b5b,
0x20001e49cc01a0a4b181c00054807bc92a6be84082505c3c8f909402a0000700b018548081f2026204413cc5de27c4c30204f19c098001ec730b10200260001702961a894e50ac22a0400028b132654cb09d01c0020741b,
0x2a4bbc13b7b6f8440080000202143201301c070410cc50627c4c195020001a0bc910803cbb81c00002c061525d25dc3f87a100721778280260000980502a07040882198a0c4f89832a02c060f90205f97786504e721e981a,
0xed81111704400164bb6244088003db79a4240f8001e42acf902816cf24413db466f34660a6208078001522a602c0a15f5d4f381b8ab42e7c96e0b60c6205edaf17b0424098003e80403d87c198a0c4f89832a02c060f9,
0x2a000098202c47ac0281513a0a4b19f201a2944bc623340300980002607840b41792f61a106a0e42ace183723807c31a8942e088bc8f94a69487401300042d292591a43086a0f01a697464b9a0444e4a013c57cb349f022,
0x72038c558a86ce1c011140278091658232503c15f01e26c0280013f270af412000596b3894823000ee09c2c9598490110004be9806101e0008cc660845e04292d36d1c23906e8cf6ce95c380742e89500e0ef0ca97d300c3,
0x212ebd2d25c1ce04c0041b83aa4a0f8a3020001e58122b2c144508601406d858963ac00828c2985004207830822c345781310a1900a882682f25ec01c108588ba2f00401d00594e210960afb6d1fe370650d706e378b1b8c,
0x7ac021969fa150bc1ed10306e0000600734029411897338c284f04c0be0900019532e27411800678f25ec1cc09804cf782004403d74af00fe0880019d01c27405a427982a01100032e4584c0200004457818201605400329,
0x10cb4fd0a85e0f3ded099206f581d8002b44b4043cf34025c1c00065204c060076e208cd00c112ee281b800048f359483778a08c3286b016bc0260412b4ba0040240000dc2615a01068052b040be2601b80061425c4c9a0,
0x8c0019480708c0901b83700091ceabfd0e661dfe0461e040cfc04600081d2ba041ae1180019d0481002615a01068052b040bed1c4c041046590058400000dc2000b5d2bc03f84000008c1d9a012ea2de7bc80fe10000007,
0x6141945624a080000110407f4014ad04c06e7bc2302401eba57807f06e000231a000e034bf1fa614195781be8610ce1aa0f44ef5903a571324406b8c95401180009465a030ea9790ca1ad783cf44e25d03a5722035c64aa0,
0x79ee282d8c13587de184368670d41100039c7580d9cf17b0b81b892126680038082fc568260403f4bc0df3cf8602b219bd686a89d078370001000698408c1943aa4a790ba40700b0800019e33015815cce2e9016118003c9
]
private def tok_16 : List Nat := [
0x39e2f61f15a48e020469a067c17c4c03b000cf5e53d9130a0c120000441fde788e12025cfa33c3e67b8cf81b0ea0f0e7b38076088000220042f4a91530365399e89804400194bca036088e787585c01d239a004825c099e0,
0x85e9520367d04c3da29ca0c81bc97101d46d25409c0002004613014cefbda68a40c20a593e239c4a05f098c21c4020094000fa01b0985687c00833e118001cf2a406cfa308130081ed38820639d2c8400000900d84c,
0x800000c81703673c1d800110228cb8370000dc431977901382002208c2644c3cc0166705003b094088000224fe144ee84f1267bc3f99f5e0f3c0400b120c7811000132260ce30f016144001dd12667d251ee80901e0304f,
0x9e0020dc1d7c907d01066000540a915301603c071977900804cbd879e1503f84004806c2a0003e8f599e0a11e01000c8170360ec5e84a09eca00a9ef0be0024708204413c000eb3961280041d3d4f9213c1f0f06d50102b,
0x3e24c8818943721387511a3a52385c20643237062bb309c0002784e09c0002f85403306ccd840234150000540041988781710e7bc0a9b909e3ac751f73963b40db080a8001e53280366e4278eb1d472c4380009e088dda1c,
0x610088001b92226099500b11cba4eb07e0986ece621c09e0001104f108189951ac11c160eb1850361300295a044000fa1de036130ad1f500a0204a19d6b217c001502a40ec1700b3ac7d04308e32ef217c99c130090503da,
0x3e88084308e35e65c4c0240a6f689900b20667050033090d14410633760cc003cf6147983f86b2105f503b883fe2d12c8330000282a02203306c2011a67866c110000cc43c0b84e00417c439ef09e088750eb0947dc198ed,
0x21ed05858502260880004003a0580c9d63e8f2c9a30b10c65c4c0240a653941bc9198208120007c909c270472464d08d0400800002719b1d4469e884011cc34270003e8f599e02a1e0100fabd161a240270000cc0740b1d6,
0x6a040c690cb03498035833020010198000140b00802406666c753d110c238cb99f79067993b2a1301c4468200c6c1d2f2631547fc61b90058001eb24f1e0189a81772060cc000841008c9e40860480001103304906d440a1,
0x32e6784c08d79802c8199c1400989906305411c108100e8211938ed4bceb45a2001ba30c722634f81c410800352588420100540014602608e0a8d4a921001e648b221800b431a280287fd92b901da3112f026000f59278f0,
0x336130750ed69698c5a0c34000a80023249e218cd99733e3a84c094696c185a0b5756eb87688564cc940a02a000204348762f40980002266506e0e9ea7c909cb78667d907c293eb36a1e01603d3460cccd8ea6a0f444308e,
0x3761481503d3461dcd382c0d46a8168333363a9a58b41d654423a003fa310150007ac940780947a267c4303300093ccd8ea518d2c260eb2a20b0001ba05420c350720fe69cd502d2c802cbc981028674d002314a25d283cf,
0x912ebcb20931feabc090003f07d86682a000218471973c02621ab0641e421051f81820480041d3d4f921396f83f08a120260540b0cd91a12a149e581210a0f4d18040da0100033c49e254290830e40480203d058002129a4,
0x264260dcb063be7c40590812824cbcb861c4ecc789f83fc314090000587580dbc55be2643fbcf05a0004308e790f3c3f82c000d041d81b0050b90e328860730dcc33098048e743541e0a8780c140c965050e21b23a473908,
0x3acd044308e1061c8cb9323982603183309007c5019c4869080608d3f46780283300078028b0d61e2800790833ce3c728c13f10da1ac338610b8a883c11e7f8708c57660cc0000a02420c350723980b4260423ac21847197,
0xec098be0997f40143f32a0fe445230029185481d80f38aa30a9bfc56d2203d4012fd00d2aa542080480011a792f60dd8120240019e1f41021a41303b2f80140107e406ca08897e0e4030c104000005c0b00a07a0000901d,
0x44a120013c97b0d042106a0e47c82035b2385e40a10b61c965291091e0359008040002804999c32802c20000066204348262f84c99507e65016c011b40905518500f0660008d3c97b06ec198330000280c840024205c8869,
0xfe0c946033000f58fa0f0096f44fa88d120678188000621241f157042000108040080019e1f4608098258220440020da8814243d99341616140898120000119903d024074eb1f410c238cb898066065e593461ac2c40885,
0xc15e404d0201d5839413460d4f38a0066fb015beb7b6f348203e0646b83284e0c42109d82b00013c2721c1dc9e53ebf009c000630c54fa13c0026a4be84c27000614e28768490006d10b86223e0f8004256963ad081cf,
0x6614c0599c14004025847524f3c420100004d0268100c4211e78487b6f348203e7d8facba0750923b5c40b41729b008000612c200a049000749a98ed1d6c25841bf07c0014604b08ea49853cf0923b43d3891d037932033,
0x6586fc0580f2ba0840030a3d02812388d60e05085b2b712e1c848d94aa0ac0028a11a67923805140670f400c56c5f83282100103a2841d3d4f921396f83f08a120040420c4cd8ea234f441307810c238cb99f33c2604682b,
0x7629606e049000e25c50e808e00146b2b0ea4252d2551b40f80028a11a6780282b062120188001041f991033000d11788a00186701880061ac280c80d3c067c4a02b000c15e40bd09a1f83a9c506a08415ab60ca1843d172,
0x104219198a01586718680c04aad81747d0ca7c8b197b126034c98210007584308e32e260108330621341fb0d38a108399c8042000188470906d02e85c6540c40030a79e1e82e9b40727a05004908e2341599e08e0001f10a,
0x3981341fb0b3d60082488e132758cb82385227405c280348c02380061a094211d63e4218cbb051301202001f09200031084376065858cc004070bb9742141d12d2581b811c00341518f65e50020430a40b816850f2d828bd,
0x4b4ec8740e14401480007f1081acbe850000c2d8401703203ceb19e11a1382790803e968241091b91e12c17b0ca13800388712518630f03ee13c0021e79e1fc4206b3f4f70bd90d8fa9692c1311b8e2827000234f25ec047,
0x71242c3300032e4c84c0530166705004e004050283cf0a44403310a4b4ec86e1311c23a067a580ea1c12a2590ca1842e01e2e43bc2700019805ceb05401e07ccf0481ca2c0330006125744d08d06a2f4f60480a8001c410a,
0xa612020014214f35ed850764410988dd19e23d2b8750e01882e0656bc078ba0ef09c000270863ac05c0b30b198c34ac80205c7c8b18664229686d2558fa1d4e384e0001980699e01c2944e8f9712a9c7406600064c4a309,
0x2e064eb1d210c238768ba32ec29840530043b80581433815050054000138470ac132758cbc2902f0a1858cc69c8bc0109f0d6654058f90345dd29b990c43042700009c1341fbcb61633186802084094f91d610c65d82898,
0x2e05a143cb616208318023980900e17701c02c120000daf2d85b0d10418c013c97b07300e0842ee5d0059088fa6700725b4b0281828dd5bc378241457201380004709c11c00017032758431323731bc2706d0003a84b04d,
0xc6009e4bd83760a4f90a50da2384c9d632e08e1489d0170a11801a042001868253ac218cbb0513014c240400284200791c0a02a52d8e31d05d1d48744b03702712f774efc9e06d000f01dd93c09c0002708e132758cbc29,
0x14a79c5009f13a65de40990480e0dc8806540840006d0704c8298708de02d6e8655c4105e6bdb08e0e00032908eec5d78cd1ac39d0606d0003887a10440c11c003891e23d4fb8240007d01085408e0902683f796c2cf5882,
0x130ca123341518f642d8e504409834a8a00a1e984b071f89552a0dc1cc388780e11a6989398cd0764949e93758a088003b97744b81d80003a0ec1c00009e3941100004212c1903a0300745e95a2a05640280802e674d0022
]
private def tok_17 : List Nat := [
0x3ac7c83188d0806ecb991c1000ec610d61a83e4bc90b4b23c06984e22e4bc93aca08000129a521d00ec002258f6f2c0b8190647d0eb02210c238199326820880003203a2f4ad11100a614190003e87584308e32e4c99132a,
0x12cc2d82b0d02c0c0229d6042235453890b839c741b44b62101100033c7ac02834450084000040420882683f096f2c4b30b3d67d040885004f25ec3410d41c82008613a759183e57cc0100019760a2c44c89802c12021049,
0x68234f619e00a0ac1815b01867049049004f10c980f01a61ce01c60d60683103b044001e5049264170248001d47482700085a7dc610c63f8db92c834208bc4b0805092001e405b79e0c05e9502b40141219d11a100003cb,
0xca89905b3681000002213225c2002200005c0b305092000eb09071239c740c608096c4b04e032100000405142103d24a08000185bca032140fb8f10800001101703210c221d636b0a21542c08013a169f7184318fe389,
0xd6001e5896616c15868020601141088d0e83c83205c35c6d0da86b06c6fd1402100020442b420e8001ec0330440600e81b2b42f4a8005010090ce99f14a088001d6710088130810d2015e597c0881004b89033ec2406822,
0x6826783502b3840c01080036a1ac3b05d338234cf005056bc4181562b40d0f60920f0008c98ed212968ea079000c213b1094b47503c0006441003b80036a1acce05d79cf70029ff33c2783b0000b81759505d00002c062ef,
0x1a8224003ca7b2a2844000796614218440b66d43c8000420cde4b4126418c438746841e41080011a6780280d0a067ca2887000170421ab79e06418045616c140101c37e55d140340f2000108190861103b8790e82044288d,
0x35623c000963e512a24a4a1086fcbbb092103fd2c08f000f2d910790861102b9b50f200185bca6108700c843108034d605c0b06144580079cf7002901112abd450890002e88808a000c2d8419d0863b4ff91013cab957aa5,
0x222ca8108000ec0cc403c9654080eb86c0007581089912e240cfc471221b01334168420c108001120cda0b421081884580211e5dcba3220161b0c106c0002284487911623c0108900001406b091220002e06411e06421c8e,
0xe1059274140d8000108863ac0600e81b39c2f4a81592b40202184400a680ce8a5126794ec0971301d8eb9116540f40001702c0f4ac82f044000cb8490440840c01d036c15e415a17a5402184400a6740419f14a25c36074,
0x6101b00693234025c360000f21b07705609a0642228336b2384c42849d0a83a85b8590b4fb8c218ca981d89e0e09143a00060a158180452ae0fc1a06b2aa1580030b7941340c84409d238dac288550b2169f718431929259,
0x32423c0028311226044800090c34588972a67c81408b0001acda85c6481d42d8890e05e41d8651ac96d2d2581ba2240024538c2781a2ff112001e5b2209a1103a8400d66d54189912e16ccf98201a1c0cd24513c1d8003ca,
0x644134220050d66d42d9820e0f29a0bd90ec1d0003d87100cc3a0050d80087707611e1340c8445066d647098850c92150750b70b2169f71843181daa60e02792286c000c144588905e0d81f9553d602c060f979adec4909e,
0xec2612824e0ea1e4ce89e33825ccf8ff55cabd528d4112000078fc5de95484879000f31ed1080ec0004b30b60a159c58021160143b02f06c0fcaa9eb0160307cbcd6f82484f1920ac000da8895061704c2500ec001e5879,
0x2544d89c0e00ec610d63f02540024513c6704b99f4940443297b138000cd11413c0c12282a0e03081d89b000f65000701b8c795789e12e6784a80068af31ed07602840ccd324294280478007929403b098116001840ed,
0x38000450740ac1340c8440d66d61405c8550b0448021162721688f12a26002a4e0ae16c3c914136109001fd1b8158000ea1da3b88a200084370fe89c0010b44789849c15c2d895028bc0a903008453c1a1f9192334ff095,
0x796c2d829eb3e40081a0942aa02c3599406618c4c2390ac00036056066469e4b410380bc2183607ef2d859552ae18c0100b00a5dc2801c00022c42062038064d605c0ba160c289701a67c0e000796c2c5880208407248974,
0x85a0a83100217a1b03a19301a03c3c9870c40004a09233ef35ed9ec20030c1a1fb0e8001e4b4101e3f02801a5543081d86c000c200787903ebbdfe8787f81880038809d0b4fb8c64b29707090418e31177aab3fc3f42c000,
0x44e2e06ca54094000798eb4b095c8184a000758431970382344819e7f40141583008a1082c04a0860fcf581c0001580c84a09400019bc968221c990630b0000359b50ee6721405c8550b02c08a0c43a87684a61027025000,
0x15e681e68070c4000e89951441580019d51608c4b8af340f340382300065de40570b6f3cdf2f013225d0e43033f0cc0400779a5f8250908d50d507a270ac3a92ca5417812800371054158002500ca928f7b1e124129bb375,
0x8808c250860d8f25ec3300ec16c4c24f3de7980aa503ae2a0d019d01a028001d10ac2bc05bcf5d216c2d8001041f80ab28378178360007900cc4007137a0543184a0001acda84a10c08c2b062614f3c0785b5d208c00097,
0x484280360002a854c078267b008c0f85b000071e4bd803e08c263ca1061c9282421400f40002349e1445002300079839250484280118004060984086900a4459417e0e4030c101c0000f40e04b0300740d84c17a73c0542e,
0x11a20c3507233cb800280c2f21440003d3ac7380e81b126248a819f0a201d27ae00d41440009011a0accf03d0000f40105b060130360261021a4028775c025c0619f2f0044392fa334d1049026000f25ec34103e20c39250,
0x4c10c25bcb0d820422800088115e5b0561a2044281d132231280290000980c818052f2cf908110a25da086c61a1a8390a5060679700050185e41300004c1444081c7960081c077232098003c97b007c28830098759a0890,
0xa20c0263411061a8392504850504c8981410589935b4b218cbcadd00a3c41501960a55c1a02a000b5c150f50540002881803a06de40bd100f3cde8994389402880068220c392504842644c0a079ec3c28148028c3028800,
0x600982183f0967aceb08d04200019bc905e0600e84c7900f44033037a8982b86333e614068300007584805805e00022833234f25ec02a05e10c1b03f096f2d85957682214318021f81a8392502e66c20a05782c95015000,
0x674ac0a8078fa41300004c08c408690fc5f0118006600a4118830b8ca01180068494026098046760118003a2158578927e2174e9bf3484fd014800038f25ec33003e2bc4905d3a66712143a86f0e41300032e0841482a,
0xd04fa0990a64c80587c33807c5001c0001d84c1f43ea0600e81b0982f5e404a36a1642d05730a1e40500000903e31822014084431d60300740d9ce2b22f4a804308808c4a1a001001cad02601af24408690381f8be004,
0xca5e430ad803c3bd020c218e848113bb24a4a9620230004bc9d3ba58e49411000616c202681f09e084001b50d61642d3cb304c8995070132ca0fa0020700700011a792f600501c0300740d84b17ad08faa1c1326ac2e80a,
0x32c15858cc004050850507643a06e8e326233d2c0750e0194bc9ae0c2890ba01e01e3bd84a6904430863bbb424494952c403c00010802028141e782361213c0f81f0001341f84260a330853b21d03747193119e9603a870,
0xfc6097480b03c000da86b0b21682b32a0c407c003c97b0cc0148760b22619405f3de0540f00032e0281981c03c0600e81b07412ce795a3ce7d4120a079af6c2380a0007d04c8988ac1dc2c9b40a615005c58338281ed81f,
0x17ab808887e654f25980970ae680c280d0140000f07d066ca9e489912e7d0fa99f03a06c069ee2b00f00f0005c006ceb1f40802380f000014218eb01803a06ce70bd39e0781d04b45074c0289d33a0280001e03e1f03e86f
]
private def tok_18 : List Nat := [
0x930a1e595910c1ec3e01b3e8c2c4b0021980782a899130c35168250c83c80500003c2bda73cd13e030ca81e000c341282e3e458c330911148440719e4b43e44e8ce53c0780000a0f619c3731a2f05f00601e10c7580e81b,
0x7b0d04450530284202825a79e3707104808286c5801f000c2de530803214c9900f0b20780f84d0a813c8425a1b84252c0730ca5ec0f00091c1d8d63da7101382f0d61ce9480f8007b06ac3b06409ad080f0000150a40b816,
0x9e3b41f0140a0f6418814000c15e404d0eac1c028140a6cb0440680c85c8118007964c99532209aa31ec8310d01d58397a00a088003cc50602ca7014710f658508a26412020b8b0b2f20d90190e0196471790420008d3c9,
0x1140784c820096d082ea1c356078001de0be0780f897340b795701155e38c6a3298dc0780018d79e6ac8887f0c804c0f8001262496f2ae55ea946a01e000758fa08e1300780101f04208811848072c35e7b0a3d0064268a0,
0x821957101f00004c4c3da79877c8181f042c29e78200b481cd60eb86d0c21ac330260002084c3e2c1c958210001750e1ac03e000ef05f614f3c2d1110d01fcd648e8608761980c86a67107a7f4283b409813000469e4bd8,
0x12e7d4ef05f3407ba238078951241008a0421642d3a54463cc098003588721821d8661a21aa2341e084003834283ae1b0f386a96219903860bc0d605a0400001d04b06479cfab070b29fc4c0080488d0368530e00b0059ad,
0xf46c5288412a8134a33f01b8954098006504c84189912e7d0fa9de33e0e02584c88e0221717e066469ec1cd0280000987c0faf2d950191327d0fa81d03612c260bd09404c000140300740dbc817a5421701e0ea07c09899,
0x32a1a005af003c000fa85f028165983d13583a8784307070ce1aa0f40c3886c8bf4ab224399b202a001940153de0500019709204c3d8670dcf2d9117803202c060140040e0fa456132ca89905a0fad05eca8c0ea3e62c21d,
0x19a39d52015000c344c8af69c8bc4f86832add16e0f97e81901d8150007580c01d0367385e9502b30b80704d074568f380513a6740700001c17c0a8140f80380001e082130ad005010038b200b01c0000a0596622604fbc5,
0x4ea1f9fa91a792f60dea427ee3fc303f94a20280000e85205c0b4287965643e01b3e8c2c4b4560043322c01504e0a0f901f04a79c5109f4680380030d2be265a700c13f1980f80002a104129f21e4518322117889682a893,
0x7900b43a811308044001f43bc0740d8947907b8a819f8950b80384688e0222483d2b412c18014040165980210ea0380000a0262180707b0ce1b9e5b1a2f85e00b8190187580e81b0702f594111106ca84c8970be6800417e,
0x980500f07c0b2cc1e8b3191c3c05417e6041963232f6fa0f00380032e0384c81102a0758581301c001828130361301c15a00a020ce9a014a054003ca6103942999e01e04c0003d056c29e79e03ac1683e8681280759819f,
0x7921d4070590221fc298540a402e2c08a134574850354b6f51f70110006c5238651246700580c6585f83d0110004c88c00e0000380381702cc2cac81b00e0000c8186160380000e10c758e701d036250a81a001001cad04b,
0x128678c980d022001869531322bda722f46627c543020d065407adc1f20683203b026000cb849132260eb02f07a234cf0050221200e0770b26d02980b01e670c98923d80fc1a95d022001828bd790be4170943e267c2680d,
0x33c64c06802000264578ab69c7c84f82832af340600b00065c24b05132260eb30d5062342419e3d66d00283f06a14c0580f2ba0140001d0362f4098003e9158088863ad0a40b816850f2c4b1590f83300982e3e458c558a5,
0x8a314e2a00a0041ec3386e7965f0bc31a02e03002838026ca088883654240559a00105f83f3c96600342b9850020008c9d610c2340700500001c010133e80440cbcb12c1f02c8cc00a218eb01617a02d8682e3e458c52894,
0x11662d45b8b903206c4f01200c008067c70988d83702404199004
]

private def toks : List Nat := tok_0 ++ tok_1 ++ tok_2 ++ tok_3 ++ tok_4 ++ tok_5 ++ tok_6 ++ tok_7 ++ tok_8 ++ tok_9 ++ tok_10 ++ tok_11 ++ tok_12 ++ tok_13 ++ tok_14 ++ tok_15 ++ tok_16 ++ tok_17 ++ tok_18

private def cmask : Nat := 0xf000000000000000000000000000000001f7a1b5a1b5a1b5a0000177a175a1df7000000000052000000000000000000011f7b1b5a1fda1f5a0000191a1b5a8889f7f7ff6e000000000000080008000000000000a9f002010008000001000004000000fff96d520441cfffff745cc3de3c00cbef3c45bfefd19ebefa04406e5808fff0431cc599b00fff0c32c47b7a00ebe082b7bfbff00000000000000002800c000004a8e002808004100001020000200080014202a80400000f7bfff7f799ffff773dffdffffffffffd5f7edcffffff7fffffff000ffffd5fffff000eb56d5fffff7ee14afabc0f570001cefffcbfff0001cefffcbfff000998c4680840004040000000100006424c0004081c002f40000008210112d00000000000081800004000200003aa3eceff9e0669bb0000000000000000000000000000ffffffffffffff679fffff9fb6f5ffffffffffffffffffffffffffff609763401c14c5

end OMA.R45L

set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro a hF hC
  refine OMA.R45L.refute_of_checkCNF hF hC 11 11 2047 63 2502 68 OMA.R45L.cmask OMA.R45L.toks ?_
  decide +kernel
