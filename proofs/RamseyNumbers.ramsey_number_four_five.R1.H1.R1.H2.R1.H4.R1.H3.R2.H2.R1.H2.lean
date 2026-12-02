import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2_H2_R1

-- Step RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H4.R1.H3.R2.H2.R1.H2

/-! Kernel-checked linear resolution refutations for weight-four first columns 204 and 210,
reusing the Apache-2.0 resolution checker and orbit symmetry framework from the parent reduction. -/

namespace OMA.R45W_R1H2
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
private theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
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
private theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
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
private def HasClique (n mask : Nat) (rows : Fin n → Fin 16 → Bool) : Prop :=
  ∃ (c : Bool) (s : Finset (Fin n)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → edgeBit mask i.val j.val = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j → edgeBit g16Mask i.val j.val = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c
private def cliquesAux (mask : Nat) (c : Bool) : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, acc => [acc.reverse]
  | _ + 1, 0, _, _ => []
  | k + 1, rem + 1, start, acc =>
    let withStart :=
      if acc.all (fun prev => edgeBit mask prev start == c) then
        cliquesAux mask c k rem (start + 1) (start :: acc)
      else []
    withStart ++ cliquesAux mask c (k + 1) rem (start + 1) acc
private lemma cliquesAux_spec (mask : Nat) (c : Bool) :
    ∀ (rem k start : Nat) (acc : List Nat),
      (∀ x ∈ acc, x < start) →
      acc.Pairwise (· > ·) →
      (∀ a ∈ acc, ∀ b ∈ acc, a < b → edgeBit mask a b = c) →
      ∀ L ∈ cliquesAux mask c k rem start acc,
        L.length = acc.length + k ∧
        L.Pairwise (· < ·) ∧
        (∀ x ∈ L, x < start + rem) ∧
        (∀ a ∈ L, ∀ b ∈ L, a < b → edgeBit mask a b = c)
  | rem, 0, start, acc, hlt, hpw, hedge, L, hL => by
    simp only [cliquesAux, List.mem_singleton] at hL
    subst hL
    refine ⟨by simp, ?_, ?_, ?_⟩
    · exact List.pairwise_reverse.mpr (hpw.imp (fun h => h))
    · intro x hx
      rw [List.mem_reverse] at hx
      exact Nat.lt_of_lt_of_le (hlt x hx) (Nat.le_add_right _ _)
    · intro a ha b hb hab
      rw [List.mem_reverse] at ha hb
      exact hedge a ha b hb hab
  | 0, k + 1, start, acc, _, _, _, L, hL => by
    simp [cliquesAux] at hL
  | rem + 1, k + 1, start, acc, hlt, hpw, hedge, L, hL => by
    unfold cliquesAux at hL
    rw [List.mem_append] at hL
    rcases hL with hL1 | hL2
    · split at hL1
      · rename_i hall
        have hall' : ∀ prev ∈ acc, edgeBit mask prev start = c := by
          intro prev hp
          exact beq_iff_eq.mp (List.all_eq_true.mp hall prev hp)
        have hlt' : ∀ x ∈ start :: acc, x < start + 1 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact Nat.lt_trans (hlt x hx') (Nat.lt_succ_self _)
        have hpw' : (start :: acc).Pairwise (· > ·) :=
          List.pairwise_cons.mpr ⟨fun x hx => hlt x hx, hpw⟩
        have hedge' : ∀ a ∈ start :: acc, ∀ b ∈ start :: acc, a < b → edgeBit mask a b = c := by
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
          · omega
          · have := hlt b hb'; omega
          · exact hall' a ha'
          · exact hedge a ha' b hb' hab
        have hres := cliquesAux_spec mask c rem k (start + 1) (start :: acc) hlt' hpw' hedge' L hL1
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres.1,
                hres.2.1, ?_, hres.2.2.2⟩
        intro x hx
        have := hres.2.2.1 x hx
        omega
      · cases hL1
    · have hlt' : ∀ x ∈ acc, x < start + 1 := fun x hx => Nat.lt_trans (hlt x hx) (Nat.lt_succ_self _)
      have hres := cliquesAux_spec mask c rem (k + 1) (start + 1) acc hlt' hpw hedge L hL2
      refine ⟨hres.1, hres.2.1, ?_, hres.2.2.2⟩
      intro x hx
      have := hres.2.2.1 x hx
      omega
private def rowBits (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => Nat.lor (bit (i * 16 + j)) (rowBits i js)
private def crossBits : List Nat → List Nat → Nat
  | [], _ => 0
  | i :: is, T => Nat.lor (rowBits i T) (crossBits is T)
private lemma testBit_rowBits (i : Nat) (T : List Nat) (w : Nat) :
    (rowBits i T).testBit w = true ↔ ∃ j ∈ T, i * 16 + j = w := by
  induction T with
  | nil => simp [rowBits]
  | cons j js ih =>
    simp [rowBits, Nat.testBit_or, testBit_bit, ih]
private lemma testBit_crossBits (S T : List Nat) (w : Nat) :
    (crossBits S T).testBit w = true ↔ ∃ i ∈ S, ∃ j ∈ T, i * 16 + j = w := by
  induction S with
  | nil => simp [crossBits]
  | cons i is ih =>
    simp [crossBits, Nat.testBit_or, testBit_rowBits, ih]
private def ramseyColorClauses (n mask : Nat) (c : Bool) (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.flatMap fun (sl, tl) =>
    let ss := cliquesAux mask c sl n 0 []
    let ts := cliquesAux g16Mask c tl 16 0 []
    ss.flatMap fun S =>
      ts.map fun T =>
        let bits := crossBits S T
        if c then (0, bits) else (bits, 0)
private def ramseyClauses (n mask : Nat) : List (Nat × Nat) :=
  ramseyColorClauses n mask true [(1, 3), (2, 2), (3, 1)] ++
  ramseyColorClauses n mask false [(1, 4), (2, 3), (3, 2), (4, 1)]
private lemma list_to_finset_fin {n : Nat} {L : List Nat}
    (hpw : L.Pairwise (· < ·)) (hlt : ∀ x ∈ L, x < n) :
    ∃ s : Finset (Fin n), s.card = L.length ∧ ∀ x : Fin n, x ∈ s ↔ x.val ∈ L := by
  let Lf : List (Fin n) := L.pmap (fun x hx => ⟨x, hx⟩) hlt
  have hnodupL : L.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  have hnodupF : Lf.Nodup := by
    refine List.Nodup.pmap (fun a _ b _ h => congrArg Fin.val h) hnodupL
  refine ⟨Lf.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodupF, List.length_pmap]
  · intro x
    simp only [List.mem_toFinset, Lf, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, hax⟩
      have : a = x.val := congrArg Fin.val hax
      exact this ▸ ha
    · intro hx
      exact ⟨x.val, hx, Fin.ext rfl⟩
private lemma ramseyColorClauses_sound {n mask : Nat} {rows : Fin n → Fin 16 → Bool}
    {a : Nat → Bool} (ha : ∀ (i : Fin n) (j : Fin 16), a (i.val * 16 + j.val) = rows i j)
    (hNo : ¬ HasClique n mask rows) (c : Bool) (sizes : List (Nat × Nat))
    (hsizes : ∀ p ∈ sizes, p.1 + p.2 = if c then 4 else 5) :
    ∀ cl ∈ ramseyColorClauses n mask c sizes, validCl a cl ∧ allBitsBelow (n * 16) cl := by
  intro cl hcl
  unfold ramseyColorClauses at hcl
  rw [List.mem_flatMap] at hcl
  rcases hcl with ⟨⟨sl, tl⟩, hst, hcl1⟩
  rw [List.mem_flatMap] at hcl1
  rcases hcl1 with ⟨S, hS, hcl2⟩
  rw [List.mem_map] at hcl2
  rcases hcl2 with ⟨T, hT, rfl⟩
  have hSspec := cliquesAux_spec mask c n sl 0 [] (by simp) (by simp) (by simp) S hS
  have hTspec := cliquesAux_spec g16Mask c 16 tl 0 [] (by simp) (by simp) (by simp) T hT
  have hSlt : ∀ x ∈ S, x < n := by simpa using hSspec.2.2.1
  have hTlt : ∀ x ∈ T, x < 16 := by simpa using hTspec.2.2.1
  obtain ⟨s, hscard, hsmem⟩ := list_to_finset_fin hSspec.2.1 hSlt
  obtain ⟨t, htcard, htmem⟩ := list_to_finset_fin hTspec.2.1 hTlt
  have hcard : s.card + t.card = if c then 4 else 5 := by
    rw [hscard, htcard, hSspec.1, hTspec.1]
    simpa using hsizes (sl, tl) hst
  have hsEdge : ∀ i ∈ s, ∀ j ∈ s, i < j → edgeBit mask i.val j.val = c := by
    intro i hi j hj hij
    exact hSspec.2.2.2 i.val ((hsmem i).mp hi) j.val ((hsmem j).mp hj) hij
  have htEdge : ∀ i ∈ t, ∀ j ∈ t, i < j → edgeBit g16Mask i.val j.val = c := by
    intro i hi j hj hij
    exact hTspec.2.2.2 i.val ((htmem i).mp hi) j.val ((htmem j).mp hj) hij
  have hNotAll : ¬ (∀ i ∈ s, ∀ j ∈ t, rows i j = c) := fun hcross =>
    hNo ⟨c, s, t, hcard, hsEdge, htEdge, hcross⟩
  push Not at hNotAll
  obtain ⟨i, hi, j, hj, hne⟩ := hNotAll
  have hbit : (crossBits S T).testBit (i.val * 16 + j.val) = true :=
    (testBit_crossBits S T _).mpr ⟨i.val, (hsmem i).mp hi, j.val, (htmem j).mp hj, rfl⟩
  have hbelow : ∀ v, (crossBits S T).testBit v = true → v < n * 16 := by
    intro v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := (testBit_crossBits S T v).mp hv
    have hx' := hSlt x hx
    have hy' := hTlt y hy
    omega
  cases c
  · refine ⟨⟨by simp, ⟨i.val * 16 + j.val, Or.inl ⟨hbit, ?_⟩⟩⟩, ?_⟩
    · rw [ha i j]
      cases h : rows i j
      · exact (hne h).elim
      · rfl
    · intro v hv
      rcases hv with h1 | h2
      · exact hbelow v h1
      · simp at h2
  · refine ⟨⟨by simp, ⟨i.val * 16 + j.val, Or.inr ⟨hbit, ?_⟩⟩⟩, ?_⟩
    · rw [ha i j]
      cases h : rows i j
      · rfl
      · exact (hne h).elim
    · intro v hv
      rcases hv with h1 | h2
      · simp at h1
      · exact hbelow v h2
private lemma ramseyClauses_sound {n mask : Nat} {rows : Fin n → Fin 16 → Bool}
    {a : Nat → Bool} (ha : ∀ (i : Fin n) (j : Fin 16), a (i.val * 16 + j.val) = rows i j)
    (hNo : ¬ HasClique n mask rows) :
    ∀ cl ∈ ramseyClauses n mask, validCl a cl ∧ allBitsBelow (n * 16) cl := by
  intro cl hcl
  unfold ramseyClauses at hcl
  rw [List.mem_append] at hcl
  rcases hcl with h1 | h2
  · exact ramseyColorClauses_sound ha hNo true _ (by decide) cl h1
  · exact ramseyColorClauses_sound ha hNo false _ (by decide) cl h2
private def IsAuto (n mask : Nat) (p : Fin n → Fin n) : Prop :=
  Function.Injective p ∧
  ∀ i j : Fin n, i ≠ j → symEdge mask (p i).val (p j).val = symEdge mask i.val j.val
private lemma isAuto_id (n mask : Nat) : IsAuto n mask id :=
  ⟨Function.injective_id, fun _ _ _ => rfl⟩
private lemma isAuto_comp {n mask : Nat} {p q : Fin n → Fin n}
    (hp : IsAuto n mask p) (hq : IsAuto n mask q) : IsAuto n mask (p ∘ q) :=
  ⟨hp.1.comp hq.1, fun i j hij => by
    show symEdge mask (p (q i)).val (p (q j)).val = symEdge mask i.val j.val
    rw [hp.2 (q i) (q j) (fun h => hij (hq.1 h)), hq.2 i j hij]⟩
private lemma hasClique_of_auto {n mask : Nat} {rows : Fin n → Fin 16 → Bool}
    {al : Fin n → Fin n} {ag : Fin 16 → Fin 16}
    (hal : IsAuto n mask al) (hag : IsAuto 16 g16Mask ag)
    (h : HasClique n mask (fun i j => rows (al i) (ag j))) :
    HasClique n mask rows := by
  classical
  obtain ⟨c, s, t, hcard, hs, ht, hcross⟩ := h
  refine ⟨c, s.image al, t.image ag, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hal.1, Finset.card_image_of_injective _ hag.1]
    exact hcard
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hne : i ≠ j := fun heq => by subst heq; exact lt_irrefl _ hxy
    have h1 : edgeBit mask (al i).val (al j).val = symEdge mask (al i).val (al j).val := by
      simp [symEdge, show (al i).val < (al j).val from hxy]
    rw [h1, hal.2 i j hne]
    rcases lt_or_gt_of_ne hne with hij | hji
    · simpa [symEdge, show i.val < j.val from hij] using hs i hi j hj hij
    · have hnot : ¬ (i.val < j.val) := by omega
      simpa [symEdge, hnot] using hs j hj i hi hji
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hne : i ≠ j := fun heq => by subst heq; exact lt_irrefl _ hxy
    have h1 : edgeBit g16Mask (ag i).val (ag j).val = symEdge g16Mask (ag i).val (ag j).val := by
      simp [symEdge, show (ag i).val < (ag j).val from hxy]
    rw [h1, hag.2 i j hne]
    rcases lt_or_gt_of_ne hne with hij | hji
    · simpa [symEdge, show i.val < j.val from hij] using ht i hi j hj hij
    · have hnot : ¬ (i.val < j.val) := by omega
      simpa [symEdge, hnot] using ht j hj i hi hji
  · intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    exact hcross i hi j hj
private def colOrderNat (n : Nat) : List (Nat × Nat) :=
  (List.range 16).flatMap (fun j => (List.range n).map (fun i => (i, j)))
private lemma mem_colOrderNat {n : Nat} {p : Nat × Nat} (hp : p ∈ colOrderNat n) :
    p.1 < n ∧ p.2 < 16 := by
  unfold colOrderNat at hp
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨j, hj, hp1⟩
  rw [List.mem_map] at hp1
  rcases hp1 with ⟨i, hi, rfl⟩
  exact ⟨List.mem_range.mp hi, List.mem_range.mp hj⟩
private def lexValNat (r : Nat → Nat → Bool) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, j) :: rest => (if r i j then 2 ^ rest.length else 0) + lexValNat r rest
private lemma lexValNat_lt (r : Nat → Nat → Bool) :
    ∀ L : List (Nat × Nat), lexValNat r L < 2 ^ L.length
  | [] => by simp [lexValNat]
  | (i, j) :: rest => by
    have ih := lexValNat_lt r rest
    simp only [lexValNat, List.length_cons, pow_succ']
    cases r i j <;> simp <;> omega
private lemma lexValNat_head_ge {r1 r2 : Nat → Nat → Bool} {i j : Nat} {rest : List (Nat × Nat)}
    (hge : lexValNat r2 ((i, j) :: rest) ≤ lexValNat r1 ((i, j) :: rest)) :
    r2 i j = true → r1 i j = true := by
  intro hr2
  have h1 := lexValNat_lt r1 rest
  cases hr1 : r1 i j
  · simp [lexValNat, hr1, hr2] at hge
    omega
  · rfl
private lemma lexValNat_tail_ge {r1 r2 : Nat → Nat → Bool} {i j : Nat} {rest : List (Nat × Nat)}
    (hge : lexValNat r2 ((i, j) :: rest) ≤ lexValNat r1 ((i, j) :: rest))
    (heq : r1 i j = r2 i j) :
    lexValNat r2 rest ≤ lexValNat r1 rest := by
  simp only [lexValNat, heq] at hge
  omega
private def extendRows (n : Nat) (rows : Fin n → Fin 16 → Bool) (i j : Nat) : Bool :=
  if h : i < n ∧ j < 16 then rows ⟨i, h.1⟩ ⟨j, h.2⟩ else false
private lemma exists_lexmax_orbit (n mask : Nat) (rows : Fin n → Fin 16 → Bool) :
    ∃ rows' : Fin n → Fin 16 → Bool,
      (HasClique n mask rows' → HasClique n mask rows) ∧
      ∀ (al : Fin n → Fin n) (ag : Fin 16 → Fin 16),
        IsAuto n mask al → IsAuto 16 g16Mask ag →
        lexValNat (extendRows n (fun i j => rows' (al i) (ag j))) (colOrderNat n) ≤
        lexValNat (extendRows n rows') (colOrderNat n) := by
  classical
  let S : Finset ((Fin n → Fin n) × (Fin 16 → Fin 16)) :=
    Finset.univ.filter (fun p => IsAuto n mask p.1 ∧ IsAuto 16 g16Mask p.2)
  have hne : S.Nonempty := ⟨(id, id), Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAuto_id n mask, isAuto_id 16 g16Mask⟩⟩
  let f : ((Fin n → Fin n) × (Fin 16 → Fin 16)) → Nat :=
    fun p => lexValNat (extendRows n (fun i j => rows (p.1 i) (p.2 j))) (colOrderNat n)
  obtain ⟨⟨al0, ag0⟩, hmem, hmax⟩ := Finset.exists_max_image S f hne
  have hauto0 : IsAuto n mask al0 ∧ IsAuto 16 g16Mask ag0 := (Finset.mem_filter.mp hmem).2
  refine ⟨fun i j => rows (al0 i) (ag0 j), fun hc => hasClique_of_auto hauto0.1 hauto0.2 hc, ?_⟩
  intro al ag hal hag
  have h1 : IsAuto n mask (al0 ∘ al) := isAuto_comp hauto0.1 hal
  have h2 : IsAuto 16 g16Mask (ag0 ∘ ag) := isAuto_comp hauto0.2 hag
  have hmem' : (al0 ∘ al, ag0 ∘ ag) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
  exact hmax (al0 ∘ al, ag0 ∘ ag) hmem'
private def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0
private def checkAuto (n mask : Nat) (p : List Nat) : Bool :=
  (List.range n).all (fun i =>
    decide (getAt p i < n) &&
    (List.range n).all (fun j =>
      if i == j then true
      else decide (getAt p i != getAt p j) && (symEdge mask (getAt p i) (getAt p j) == symEdge mask i j)))
private lemma checkAuto_lt {n mask : Nat} {p : List Nat} (hc : checkAuto n mask p = true)
    {i : Nat} (hi : i < n) : getAt p i < n := by
  unfold checkAuto at hc
  have h1 := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at h1
  exact of_decide_eq_true h1.1
private lemma checkAuto_isAuto {n mask : Nat} {p : List Nat} (hc : checkAuto n mask p = true) :
    IsAuto n mask (fun i => ⟨getAt p i.val, checkAuto_lt hc i.isLt⟩) := by
  have hpair : ∀ i j : Fin n, i ≠ j →
      getAt p i.val ≠ getAt p j.val ∧
      symEdge mask (getAt p i.val) (getAt p j.val) = symEdge mask i.val j.val := by
    intro i j hij
    unfold checkAuto at hc
    have h1 := List.all_eq_true.mp hc i.val (List.mem_range.mpr i.isLt)
    rw [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 j.val (List.mem_range.mpr j.isLt)
    have hne : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
    rw [hne] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
      beq_iff_eq] at h2
    exact h2
  refine ⟨fun i j hij => ?_, fun i j hij => (hpair i j hij).2⟩
  by_contra hne
  exact (hpair i j hne).1 (congrArg Fin.val hij)
private def diffPairsAux (al ag : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (i, j) :: rest, d =>
    match d with
    | 0 => []
    | d' + 1 =>
      let u := i * 16 + j
      let v := getAt al i * 16 + getAt ag j
      if u == v then diffPairsAux al ag rest (d' + 1)
      else (u, v) :: diffPairsAux al ag rest d'
private def symChainClauses : Option Nat → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | _, [], nv => ([], nv)
  | prev, (u, v) :: rest, nv =>
    let pneg := match prev with | none => 0 | some e => bit e
    let cIneq := (bit u, Nat.lor pneg (bit v))
    match rest with
    | [] => ([cIneq], nv)
    | _ :: _ =>
      let e := nv
      let cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
      let cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
      let (more, nv') := symChainClauses (some e) rest (nv + 1)
      (cIneq :: cEq1 :: cEq2 :: more, nv')
private def symClausesAux (n : Nat) (autsL autsG : List (List Nat)) :
    List (Nat × Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (ai, gi, d) :: specs, nv =>
    let al := autsL.getD ai []
    let ag := autsG.getD gi []
    let pairs := diffPairsAux al ag (colOrderNat n) d
    let (cls, nv') := symChainClauses none pairs nv
    cls ++ symClausesAux n autsL autsG specs nv'
private lemma validCl_agree {a a' : Nat → Bool} {nv : Nat} {c : Nat × Nat}
    (hv : validCl a c) (hb : allBitsBelow nv c) (hagree : ∀ v < nv, a' v = a v) :
    validCl a' c := by
  refine ⟨hv.1, ?_⟩
  obtain ⟨v, hw⟩ := hv.2
  refine ⟨v, ?_⟩
  rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
  · left; exact ⟨hp, by rw [hagree v (hb v (Or.inl hp)), ha]⟩
  · right; exact ⟨hn, by rw [hagree v (hb v (Or.inr hn)), ha]⟩
private lemma land_bit_zero_of_ne {u v : Nat} (hne : u ≠ v) : bit u &&& bit v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.testBit_and, testBit_bit, testBit_bit, Nat.zero_testBit]
  by_cases hu : u = w
  · subst hu; simp [hne.symm]
  · simp [hu]
private lemma land_bit_lor {x y z : Nat} (h1 : x &&& y = 0) (h2 : x &&& z = 0) :
    x &&& (y ||| z) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  have h1' : (x &&& y).testBit w = false := by rw [h1]; simp
  have h2' : (x &&& z).testBit w = false := by rw [h2]; simp
  rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
  rw [Nat.testBit_and] at h1' h2'
  revert h1' h2'
  cases x.testBit w <;> cases y.testBit w <;> cases z.testBit w <;> simp
private lemma land_lor_bit {x y z : Nat} (h1 : x &&& z = 0) (h2 : y &&& z = 0) :
    (x ||| y) &&& z = 0 := by
  rw [land_comm_local]
  exact land_bit_lor (by rw [land_comm_local]; exact h1) (by rw [land_comm_local]; exact h2)
private lemma symChainClauses_sound {n : Nat} {al ag : List Nat}
    (hal : ∀ i < n, getAt al i < n) (hag : ∀ j < 16, getAt ag j < 16)
    {r1 r2 : Nat → Nat → Bool} :
    ∀ (L : List (Nat × Nat)) (d : Nat) (prev : Option Nat) (nv : Nat)
      (a : Nat → Bool) (prefOk : Bool),
      n * 16 ≤ nv →
      (∀ (i : Nat) (j : Nat), i < n → j < 16 →
        a (i * 16 + j) = r1 i j ∧ a (getAt al i * 16 + getAt ag j) = r2 i j) →
      (∀ p ∈ L, p.1 < n ∧ p.2 < 16) →
      (prev = none → prefOk = true) →
      (∀ p, prev = some p → p < nv ∧ n * 16 ≤ p ∧ a p = prefOk) →
      (prefOk = true → lexValNat r2 L ≤ lexValNat r1 L) →
      let res := symChainClauses prev (diffPairsAux al ag L d) nv
      nv ≤ res.2 ∧
      ∃ a' : Nat → Bool,
        (∀ v < nv, a' v = a v) ∧
        ∀ cl ∈ res.1, validCl a' cl ∧ allBitsBelow res.2 cl := by
  intro L
  induction L with
  | nil =>
    intro d prev nv a prefOk _ _ _ _ _ _
    simp only [diffPairsAux, symChainClauses]
    exact ⟨le_rfl, a, fun _ _ => rfl, by simp⟩
  | cons ij rest ih =>
    rcases ij with ⟨i, j⟩
    intro d prev nv a prefOk hnv ha hL hnone hsome hlex
    have hij : i < n ∧ j < 16 := hL (i, j) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < n ∧ p.2 < 16 := fun p hp => hL p (List.mem_cons_of_mem _ hp)
    cases d with
    | zero =>
      simp only [diffPairsAux, symChainClauses]
      exact ⟨le_rfl, a, fun _ _ => rfl, by simp⟩
    | succ d' =>
      simp only [diffPairsAux]
      set u := i * 16 + j
      set v := getAt al i * 16 + getAt ag j
      have hu_lt : u < n * 16 := by have := hij.1; have := hij.2; omega
      have hv_lt : v < n * 16 := by
        have := hal i hij.1; have := hag j hij.2; omega
      have hau : a u = r1 i j := (ha i j hij.1 hij.2).1
      have hav : a v = r2 i j := (ha i j hij.1 hij.2).2
      by_cases huv : u = v
      · simp only [beq_iff_eq, huv, ↓reduceIte]
        have hreq : r1 i j = r2 i j := by rw [← hau, ← hav, huv]
        exact ih (d' + 1) prev nv a prefOk hnv ha hrest hnone hsome
          (fun hp => lexValNat_tail_ge (hlex hp) hreq)
      · have hbeq : (u == v) = false := beq_false_of_ne huv
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        unfold symChainClauses
        set pneg := match prev with | none => 0 | some e => bit e
        set cIneq := (bit u, Nat.lor pneg (bit v))
        have hpneg_lt : ∀ w, pneg.testBit w = true → w < nv := by
          intro w hw
          cases prev with
          | none => simp [pneg] at hw
          | some p =>
            simp only [pneg, testBit_bit, decide_eq_true_eq] at hw
            subst hw; exact (hsome p rfl).1
        have hpneg_u : bit u &&& pneg = 0 := by
          cases prev with
          | none => simp [pneg]
          | some p =>
            have hpge := (hsome p rfl).2.1
            exact land_bit_zero_of_ne (by omega)
        have hcIneq_below : allBitsBelow nv cIneq := by
          intro w hw
          rcases hw with h1 | h2
          · simp only [cIneq, testBit_bit, decide_eq_true_eq] at h1; omega
          · simp only [cIneq, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h2
            rcases h2 with h2a | rfl
            · exact hpneg_lt w h2a
            · omega
        have hcIneq_valid : validCl a cIneq := by
          refine ⟨land_bit_lor hpneg_u (land_bit_zero_of_ne huv), ?_⟩
          cases hpok : prefOk
          · cases prev with
            | none => have := hnone rfl; rw [hpok] at this; cases this
            | some p =>
              refine ⟨p, Or.inr ⟨?_, (hsome p rfl).2.2.trans hpok⟩⟩
              simp [cIneq, pneg, Nat.testBit_or, testBit_bit]
          · have hge := lexValNat_head_ge (hlex hpok)
            cases hrv : a v
            · exact ⟨v, Or.inr ⟨by simp [cIneq, Nat.testBit_or, testBit_bit], hrv⟩⟩
            · have hr2 : r2 i j = true := hav.symm.trans hrv
              have hr1 : r1 i j = true := hge hr2
              exact ⟨u, Or.inl ⟨by simp [cIneq, testBit_bit], hau.trans hr1⟩⟩
        cases htail : diffPairsAux al ag rest d' with
        | nil =>
          dsimp only
          refine ⟨le_rfl, a, fun _ _ => rfl, ?_⟩
          intro cl hcl
          simp only [List.mem_singleton] at hcl
          subst hcl
          exact ⟨hcIneq_valid, hcIneq_below⟩
        | cons hd tl =>
          dsimp only
          set e := nv
          set cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
          set cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
          let prefOk' : Bool := prefOk && (a u == a v)
          let a1 : Nat → Bool := fun w => if w = e then prefOk' else a w
          have ha1_lt : ∀ w < nv, a1 w = a w := fun w hw => if_neg (by omega)
          have ha1_e : a1 e = prefOk' := if_pos rfl
          have ha1_rows : ∀ (i' j' : Nat), i' < n → j' < 16 →
              a1 (i' * 16 + j') = r1 i' j' ∧ a1 (getAt al i' * 16 + getAt ag j') = r2 i' j' := by
            intro i' j' hi' hj'
            have h1 : i' * 16 + j' < nv := by omega
            have h2 : getAt al i' * 16 + getAt ag j' < nv := by
              have := hal i' hi'; have := hag j' hj'; omega
            rw [ha1_lt _ h1, ha1_lt _ h2]
            exact ha i' j' hi' hj'
          have hlex' : prefOk' = true → lexValNat r2 rest ≤ lexValNat r1 rest := by
            intro hp'
            simp only [prefOk', Bool.and_eq_true, beq_iff_eq] at hp'
            exact lexValNat_tail_ge (hlex hp'.1) (by rw [← hau, ← hav, hp'.2])
          have hrec := ih d' (some e) (nv + 1) a1 prefOk' (by omega) ha1_rows hrest
            (by intro h; cases h)
            (fun p hp => by
              injection hp with hpe; subst hpe
              exact ⟨Nat.lt_succ_self _, hnv, ha1_e⟩)
            hlex'
          rw [htail] at hrec
          set sub := symChainClauses (some e) (hd :: tl) (nv + 1)
          have hnv_le : nv + 1 ≤ sub.2 := hrec.1
          obtain ⟨a', ha'agree, hsub⟩ := hrec.2
          have ha'_lt : ∀ w < nv, a' w = a w := fun w hw =>
            (ha'agree w (by omega)).trans (ha1_lt w hw)
          have ha'_e : a' e = prefOk' := (ha'agree e (Nat.lt_succ_self _)).trans ha1_e
          have hpneg_e : bit e &&& pneg = 0 := by
            cases prev with
            | none => simp [pneg]
            | some p => exact land_bit_zero_of_ne (by have := (hsome p rfl).1; omega)
          have hpneg_v : bit v &&& pneg = 0 := by
            cases prev with
            | none => simp [pneg]
            | some p => exact land_bit_zero_of_ne (by have := (hsome p rfl).2.1; omega)
          have hcEq1_valid : validCl a' cEq1 := by
            refine ⟨land_bit_lor (land_bit_lor hpneg_e (land_bit_zero_of_ne (by omega)))
                     (land_bit_zero_of_ne (by omega)), ?_⟩
            cases hpok : prefOk
            · cases prev with
              | none => have := hnone rfl; rw [hpok] at this; cases this
              | some p =>
                refine ⟨p, Or.inr ⟨by simp [cEq1, pneg, Nat.testBit_or, testBit_bit],
                  (ha'_lt p (hsome p rfl).1).trans ((hsome p rfl).2.2.trans hpok)⟩⟩
            · cases h1 : a u
              · exact ⟨u, Or.inr ⟨by simp [cEq1, Nat.testBit_or, testBit_bit],
                  (ha'_lt u (by omega)).trans h1⟩⟩
              · cases h2 : a v
                · exact ⟨v, Or.inr ⟨by simp [cEq1, Nat.testBit_or, testBit_bit],
                    (ha'_lt v (by omega)).trans h2⟩⟩
                · exact ⟨e, Or.inl ⟨by simp [cEq1, testBit_bit], by simp [ha'_e, prefOk', hpok, h1, h2]⟩⟩
          have hcEq2_valid : validCl a' cEq2 := by
            refine ⟨land_lor_bit (land_lor_bit hpneg_u hpneg_v) hpneg_e, ?_⟩
            cases hpok : prefOk
            · cases prev with
              | none => have := hnone rfl; rw [hpok] at this; cases this
              | some p =>
                refine ⟨p, Or.inr ⟨by simp [cEq2, pneg, testBit_bit],
                  (ha'_lt p (hsome p rfl).1).trans ((hsome p rfl).2.2.trans hpok)⟩⟩
            · cases h1 : a u
              · cases h2 : a v
                · exact ⟨e, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                    by simp [ha'_e, prefOk', hpok, h1, h2]⟩⟩
                · exact ⟨v, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                    (ha'_lt v (by omega)).trans h2⟩⟩
              · exact ⟨u, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                  (ha'_lt u (by omega)).trans h1⟩⟩
          have hcEq1_below : allBitsBelow sub.2 cEq1 := by
            intro w hw
            rcases hw with h1 | h2
            · simp only [cEq1, testBit_bit, decide_eq_true_eq] at h1; omega
            · simp only [cEq1, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h2
              rcases h2 with (h2a | rfl) | rfl
              · have := hpneg_lt w h2a; omega
              · omega
              · omega
          have hcEq2_below : allBitsBelow sub.2 cEq2 := by
            intro w hw
            rcases hw with h1 | h2
            · simp only [cEq2, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h1
              rcases h1 with (rfl | rfl) | rfl <;> omega
            · have := hpneg_lt w h2; omega
          refine ⟨by omega, a', ha'_lt, ?_⟩
          intro cl hcl
          rcases List.mem_cons.mp hcl with rfl | hcl1
          · exact ⟨validCl_agree hcIneq_valid hcIneq_below ha'_lt,
                   fun w hw => Nat.lt_of_lt_of_le (hcIneq_below w hw) (by omega)⟩
          · rcases List.mem_cons.mp hcl1 with rfl | hcl2
            · exact ⟨hcEq1_valid, hcEq1_below⟩
            · rcases List.mem_cons.mp hcl2 with rfl | hcl3
              · exact ⟨hcEq2_valid, hcEq2_below⟩
              · exact hsub cl hcl3
private lemma symClausesAux_sound {n mask : Nat}
    {rows : Fin n → Fin 16 → Bool}
    (hLex : ∀ (al : Fin n → Fin n) (ag : Fin 16 → Fin 16),
      IsAuto n mask al → IsAuto 16 g16Mask ag →
      lexValNat (extendRows n (fun i j => rows (al i) (ag j))) (colOrderNat n) ≤
      lexValNat (extendRows n rows) (colOrderNat n))
    {autsL autsG : List (List Nat)}
    (hAutsL : autsL.all (checkAuto n mask) = true)
    (hAutsG : autsG.all (checkAuto 16 g16Mask) = true) :
    ∀ (specs : List (Nat × Nat × Nat)) (nv : Nat) (a : Nat → Bool),
      n * 16 ≤ nv →
      (∀ (i : Fin n) (j : Fin 16), a (i.val * 16 + j.val) = rows i j) →
      (∀ sp ∈ specs, sp.1 < autsL.length ∧ sp.2.1 < autsG.length) →
      ∃ a' : Nat → Bool,
        (∀ v < nv, a' v = a v) ∧
        ∀ cl ∈ symClausesAux n autsL autsG specs nv, validCl a' cl := by
  intro specs
  induction specs with
  | nil =>
    intro nv a _ _ _
    exact ⟨a, fun _ _ => rfl, by simp [symClausesAux]⟩
  | cons sp rest ih =>
    rcases sp with ⟨ai, gi, d⟩
    intro nv a hnv ha hsp
    have hbd := hsp (ai, gi, d) List.mem_cons_self
    have hrest : ∀ s ∈ rest, s.1 < autsL.length ∧ s.2.1 < autsG.length :=
      fun s hs => hsp s (List.mem_cons_of_mem _ hs)
    have hal_mem : autsL.getD ai [] ∈ autsL := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbd.1, Option.getD_some]
      exact List.getElem_mem hbd.1
    have hag_mem : autsG.getD gi [] ∈ autsG := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbd.2, Option.getD_some]
      exact List.getElem_mem hbd.2
    have hal_chk : checkAuto n mask (autsL.getD ai []) = true :=
      List.all_eq_true.mp hAutsL _ hal_mem
    have hag_chk : checkAuto 16 g16Mask (autsG.getD gi []) = true :=
      List.all_eq_true.mp hAutsG _ hag_mem
    let alFn : Fin n → Fin n := fun i => ⟨getAt (autsL.getD ai []) i.val, checkAuto_lt hal_chk i.isLt⟩
    let agFn : Fin 16 → Fin 16 := fun j => ⟨getAt (autsG.getD gi []) j.val, checkAuto_lt hag_chk j.isLt⟩
    have hlex1 := hLex alFn agFn (checkAuto_isAuto hal_chk) (checkAuto_isAuto hag_chk)
    have ha_ext : ∀ i j, i < n → j < 16 →
        a (i * 16 + j) = extendRows n rows i j ∧
        a (getAt (autsL.getD ai []) i * 16 + getAt (autsG.getD gi []) j) =
          extendRows n (fun i' j' => rows (alFn i') (agFn j')) i j := by
      intro i j hi hj
      constructor
      · simp [extendRows, hi, hj, ha ⟨i, hi⟩ ⟨j, hj⟩]
      · simp only [extendRows, hi, hj, and_self, ↓reduceDIte]
        exact ha (alFn ⟨i, hi⟩) (agFn ⟨j, hj⟩)
    have hchain := symChainClauses_sound
      (fun i hi => checkAuto_lt hal_chk hi)
      (fun j hj => checkAuto_lt hag_chk hj)
      (colOrderNat n) d none nv a true hnv ha_ext
      (fun p hp => mem_colOrderNat hp)
      (fun _ => rfl) (fun p hp => by cases hp) (fun _ => hlex1)
    set res := symChainClauses none (diffPairsAux (autsL.getD ai []) (autsG.getD gi []) (colOrderNat n) d) nv
    have hnv_le : nv ≤ res.2 := hchain.1
    obtain ⟨a1, ha1_agree, hcls1⟩ := hchain.2
    have ha1_rows : ∀ (i : Fin n) (j : Fin 16), a1 (i.val * 16 + j.val) = rows i j := by
      intro i j
      have hlt : i.val * 16 + j.val < nv := by have := i.isLt; have := j.isLt; omega
      rw [ha1_agree _ hlt, ha i j]
    obtain ⟨a2, ha2_agree, hcls2⟩ := ih res.2 a1 (le_trans hnv hnv_le) ha1_rows hrest
    refine ⟨a2, fun v hv => (ha2_agree v (lt_of_lt_of_le hv hnv_le)).trans (ha1_agree v hv), ?_⟩
    intro cl hcl
    unfold symClausesAux at hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact validCl_agree (hcls1 cl h1).1 (hcls1 cl h1).2 ha2_agree
    · exact hcls2 cl h2
private def columnClauses (n col : Nat) : List (Nat × Nat) :=
  (List.finRange n).map fun i =>
    if col.testBit (n - 1 - i.val) then (bit (i.val * 16), 0)
    else (0, bit (i.val * 16))

private lemma columnClauses_sound {n col : Nat} {a : Nat → Bool}
    (ha : ∀ i : Fin n, a (i.val * 16) = col.testBit (n - 1 - i.val)) :
    ∀ cl ∈ columnClauses n col, validCl a cl := by
  intro cl hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  split
  next h =>
    refine ⟨by simp, i.val * 16, Or.inl ⟨by simp [testBit_bit], (ha i).trans h⟩⟩
  next h =>
    refine ⟨by simp, i.val * 16, Or.inr ⟨by simp [testBit_bit], ?_⟩⟩
    simpa [ha i] using Bool.eq_false_iff.mpr h

private def checkColumn (n mask col depth tokBits tokMask perChunkM1 steps chainFuel : Nat)
    (autsL autsG : List (List Nat)) (symSpec : List (Nat × Nat × Nat))
    (rMask sMask : Nat) (chunks : List Nat) : Bool :=
  let rCls := filterMask rMask (ramseyClauses n mask)
  let sCls := filterMask sMask ((symClausesAux n autsL autsG symSpec (n * 16)) ++ columnClauses n col)
  match loadTree depth (rCls ++ sCls) with
  | none => false
  | some t =>
    runSteps tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel
private theorem refute_of_checkColumn (n mask col depth tokBits tokMask perChunkM1 steps chainFuel : Nat)
    (autsL autsG : List (List Nat)) (symSpec : List (Nat × Nat × Nat))
    (rMask sMask : Nat) (chunks : List Nat)
    (hAutsL : autsL.all (checkAuto n mask) = true)
    (hAutsG : autsG.all (checkAuto 16 g16Mask) = true)
    (hSpec : symSpec.all (fun sp => decide (sp.1 < autsL.length) && decide (sp.2.1 < autsG.length)) = true)
    (hCheck : checkColumn n mask col depth tokBits tokMask perChunkM1 steps chainFuel autsL autsG symSpec rMask sMask chunks = true)
    (rows' : Fin n → Fin 16 → Bool)
    (hLex : ∀ (al : Fin n → Fin n) (ag : Fin 16 → Fin 16),
       IsAuto n mask al → IsAuto 16 g16Mask ag →
       lexValNat (extendRows n (fun i j => rows' (al i) (ag j))) (colOrderNat n) ≤
       lexValNat (extendRows n rows') (colOrderNat n))
    (hCol : ∀ i : Fin n, rows' i 0 = col.testBit (n - 1 - i.val)) :
    HasClique n mask rows' := by
  by_contra hNo
  let a0 : Nat → Bool := fun v =>
    if h : v < n * 16 then rows' ⟨v / 16, by omega⟩ ⟨v % 16, by omega⟩ else false
  have ha0 : ∀ (i : Fin n) (j : Fin 16), a0 (i.val * 16 + j.val) = rows' i j := by
    intro i j
    have hlt : i.val * 16 + j.val < n * 16 := by have := i.isLt; have := j.isLt; omega
    simp only [a0, hlt, ↓reduceDIte]
    have hdiv : (i.val * 16 + j.val) / 16 = i.val := by have := j.isLt; omega
    have hmod : (i.val * 16 + j.val) % 16 = j.val := by have := j.isLt; omega
    congr 1 <;> exact Fin.ext (by assumption)
  have hSpec' : ∀ sp ∈ symSpec, sp.1 < autsL.length ∧ sp.2.1 < autsG.length := by
    intro sp hsp
    have h1 := List.all_eq_true.mp hSpec sp hsp
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    exact h1
  obtain ⟨aExt, hAgree, hSym⟩ := symClausesAux_sound hLex hAutsL hAutsG symSpec (n * 16) a0 le_rfl ha0 hSpec'
  have hRam := ramseyClauses_sound ha0 hNo
  have hAllValid : ∀ cl ∈ filterMask rMask (ramseyClauses n mask) ++
      filterMask sMask ((symClausesAux n autsL autsG symSpec (n * 16)) ++ columnClauses n col), validCl aExt cl := by
    intro cl hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · have hm := mem_filterMask h1
      exact validCl_agree (hRam cl hm).1 (hRam cl hm).2 hAgree
    · rcases List.mem_append.mp (mem_filterMask h2) with hs | hu
      · exact hSym cl hs
      · apply columnClauses_sound (a := aExt) (col := col) _ cl hu
        intro i
        have hi := i.isLt
        have hh := hAgree (i.val * 16) (by omega)
        rw [hh]
        simpa using (ha0 i 0).trans (hCol i)
  unfold checkColumn at hCheck
  dsimp only at hCheck
  cases hload : loadTree depth (filterMask rMask (ramseyClauses n mask) ++
      filterMask sMask ((symClausesAux n autsL autsG symSpec (n * 16)) ++ columnClauses n col)) with
  | none => rw [hload] at hCheck; cases hCheck
  | some t =>
    rw [hload] at hCheck
    exact runSteps_sound steps t _ chainFuel (loadTree_all hAllValid hload) hCheck


private def leftAuts : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [0, 7, 6, 5, 4, 3, 2, 1], [1, 0, 7, 6, 5, 4, 3, 2], [1, 2, 3, 4, 5, 6, 7, 0], [2, 1, 0, 7, 6, 5, 4, 3], [2, 3, 4, 5, 6, 7, 0, 1], [3, 2, 1, 0, 7, 6, 5, 4], [3, 4, 5, 6, 7, 0, 1, 2], [4, 3, 2, 1, 0, 7, 6, 5], [4, 5, 6, 7, 0, 1, 2, 3], [5, 4, 3, 2, 1, 0, 7, 6], [5, 6, 7, 0, 1, 2, 3, 4], [6, 5, 4, 3, 2, 1, 0, 7], [6, 7, 0, 1, 2, 3, 4, 5], [7, 0, 1, 2, 3, 4, 5, 6], [7, 6, 5, 4, 3, 2, 1, 0]]

private def rightAuts : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [1, 5, 0, 7, 2, 6, 3, 4, 14, 15, 11, 8, 13, 10, 9, 12], [2, 0, 4, 6, 7, 1, 5, 3, 11, 14, 13, 10, 15, 12, 8, 9], [3, 7, 6, 0, 5, 4, 2, 1, 12, 10, 9, 15, 8, 14, 13, 11], [4, 2, 7, 5, 3, 0, 1, 6, 10, 8, 12, 13, 9, 15, 11, 14], [5, 6, 1, 4, 0, 3, 7, 2, 9, 12, 8, 14, 10, 11, 15, 13], [6, 3, 5, 2, 1, 7, 4, 0, 15, 13, 14, 9, 11, 8, 12, 10], [7, 4, 3, 1, 6, 2, 0, 5, 13, 11, 15, 12, 14, 9, 10, 8]]

private def specs : List (Nat × Nat × Nat) := [(0,1,12), (0,2,12), (0,3,12), (0,4,12), (0,5,12), (0,6,12), (0,7,12), (1,0,12), (1,1,12), (1,2,12), (1,3,12), (1,4,12), (1,5,12), (1,6,12), (1,7,12), (2,0,12), (2,1,12), (2,2,12), (2,3,12), (2,4,12), (2,5,12), (2,6,12), (2,7,12), (3,0,12), (3,1,12), (3,2,12), (3,3,12), (3,4,12), (3,5,12), (3,6,12), (3,7,12), (4,0,12), (4,1,12), (4,2,12), (4,3,12), (4,4,12), (4,5,12), (4,6,12), (4,7,12), (5,0,12), (5,1,12), (5,2,12), (5,3,12), (5,4,12), (5,5,12), (5,6,12), (5,7,12), (6,0,12), (6,1,12), (6,2,12), (6,3,12), (6,4,12), (6,5,12), (6,6,12), (6,7,12), (7,0,12), (7,1,12), (7,2,12), (7,3,12), (7,4,12), (7,5,12), (7,6,12), (7,7,12), (8,0,12), (8,1,12), (8,2,12), (8,3,12), (8,4,12), (8,5,12), (8,6,12), (8,7,12), (9,0,12), (9,1,12), (9,2,12), (9,3,12), (9,4,12), (9,5,12), (9,6,12), (9,7,12), (10,0,12), (10,1,12), (10,2,12), (10,3,12), (10,4,12), (10,5,12), (10,6,12), (10,7,12), (11,0,12), (11,1,12), (11,2,12), (11,3,12), (11,4,12), (11,5,12), (11,6,12), (11,7,12), (12,0,12), (12,1,12), (12,2,12), (12,3,12), (12,4,12), (12,5,12), (12,6,12), (12,7,12), (13,0,12), (13,1,12), (13,2,12), (13,3,12), (13,4,12), (13,5,12), (13,6,12), (13,7,12), (14,0,12), (14,1,12), (14,2,12), (14,3,12), (14,4,12), (14,5,12), (14,6,12), (14,7,12), (15,0,12), (15,1,12), (15,2,12), (15,3,12), (15,4,12), (15,5,12), (15,6,12), (15,7,12)]

private theorem autL_ok : leftAuts.all (checkAuto 8 59186376) = true := by decide +kernel

private theorem autG_ok : rightAuts.all (checkAuto 16 g16Mask) = true := by decide +kernel

private theorem specs_ok : specs.all (fun sp => decide (sp.1 < leftAuts.length) && decide (sp.2.1 < rightAuts.length)) = true := by decide +kernel

private abbrev Rows := Fin 8 → Fin 16 → Bool

private def Maximal (r : Rows) : Prop :=
  ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
    IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
    lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
    lexValNat (extendRows 8 r) (colOrderNat 8)

private def firstColumn := (List.range 8).map (fun i => (i, 0))
private def word (c : Fin 8 → Bool) : Nat :=
  lexValNat (fun i _ => c (Fin.ofNat 8 i)) firstColumn

private theorem packedBits : ∀ (a b c d e f g h : Bool) (i : Fin 8),
    (![a,b,c,d,e,f,g,h] : Fin 8 → Bool) i =
      (word ![a,b,c,d,e,f,g,h]).testBit (8 - 1 - i.val) := by decide +kernel

private theorem firstColumnBits (c : Fin 8 → Bool) (i : Fin 8) :
    c i = (word c).testBit (8 - 1 - i.val) := by
  have heq : (![c 0,c 1,c 2,c 3,c 4,c 5,c 6,c 7] : Fin 8 → Bool) = c := by
    funext j
    fin_cases j <;> rfl
  simpa only [heq] using packedBits (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) i

private def c210_0 : List Nat := [
0x9b8ce50292d6cb17f78ef4001bbc01804252cc03fb3105e69c16a7f00eafcd445f91281b79800661364149a4b1117e44a73b12818d3d8a862afc6cef200117642a06de20015c2bf1adbc00026c05669536ab725888598eef,
0x12bf778032534c939c5f9124b1033316734cd1dd347108ec002b7dde69377800de60140312ade04a7796f2001bc0d3a6d4e60a7780008bb217798290546937a6f500717e44a06de60015bab81b1bd40000925801d3f82d,
0xcedb841482a3496a55bef595c88b3aee20136c372b49ce9b8ed7ee4de3bc948dc5b5571ad5dacb8f722e4dcab5d45ed6a9100006c0c27d4de0e7790008bf22778ef1000a455c9d9522002c26f20560b0d2a3b00a01939a3b,
0xb9f742e8dd2a2f74eea5d5bad75eec278bb2a44004ae0309e81ba7802ca4d5d9d695c0022fc89401bd00008e6840dda0278261bcc000e01ccaed660160289e13d037a480029251d4c3474002ba524752570008bb215366e6,
0xaa159da294284a50004e28b80f93780d52c1cc33a9561401c17a7f52a001843420ba17c45bb28b8002d8a910560b0d2db695eadc6b9a44431724226ddc19bf6d80900fb7f376dc59b9b76e9a6dbdbd2575cbb6f732dc5ce,
0xac2cf486a060fe20111646bff80f22e01c04a56b055f5295785155bab4d781f26f01aaed4b1d6144001fad1ec8157720d5cab4d7a1983e4de034ac2bb8143a873bff7fc28851000d7baf35debad73ae1af03e4de034a0a96,
0x90c22cd6033730c3c32a92000a537a0546bca481b80d682aed498850ac165a1aa406c7b584c5e59a0e80c9a950ea5000307528e5552076610e681b88b682a50000730cca4d4900d5280022ec85de37fb23e043500a4174b2,
0x5a0b939a91000a44018042534caac8a20560b0d2a738bf2265792c00e43503294054692c4533b134d2c54335240353a2930660d13900f52ae55522a51001dc3cb58736228510000e619985295000ae9490660d082dcab9a,
0x281ad4ca930000f41c83b6689e44b80b720a7c4a9396a0a50003334f821c233344f212405a7b526001983310fe8ec00562aff6cac0581b068ec3d87c4418fc5100500c4ab78129522a499eb490542880002b0589cd49000,
0x58a11405a7b52600199b0a10ecd024a7b016031630e43b0b1d5a1310e6e4e2e00052c0f41cb344ea25c4380a71aaa02dbfe000ccd3e08766812423a7b4f202d4b0008c4c202da94666a4c43b340929ec05ac61c876163a9b,
0x6c095e2e80058c390ec2c7538a6c2f86b7144d1a3b96135170002934764a54980005e0b53fbfe0009d81682e34c8ec3ea21673375612242581fe6c8600c2a4c2c0547fd1701e8396689d44b8870140519bb8d58e16c7247c,
0x44cce56c92d95c81652cb721c4057c89e00124a2f8ff26d2526d83595c002494934af17c0012c03206e6e2c70b617c722b258a1cc05b0e53e1862f0008b802d641da53c17d4fb8a268d1e2ea056cb0c8871015f317400492,
0x6fcc350355c0016c2e45afb9372a8bdaeb5b45c004921febc57a90f226451bf55d001176572059b8c35292066cd570004b76ca41480af895c0024936020c4925bc5d00117a2e45d016b20719da53c16c2fb8a53e4d1a389e,
0x6cc94aae0004f80f41cb344fa0284f5c5b5571ad65c7ab84b00c81b9b8ce56385b0be4b4722b251ab1439835016c3d4083b3584e9ad89f720251a3a265b2b487189e001572aee76dc39d771674dc7b928bcb696e46090205,
0xb1e9f5a3d900140504aaf5928b1e6f0fa36e6b1ba44e2495880029e016b194e1d8ac2002af033068ccf0d55fc378730ee1e6c2d89af908ac0001853090b757c003348bb57102b6540d3758712d0ef1faaf0009b8c3503365,
0xc23914fac501760c004dc61a18503561b8b6a82a5c6b58c2ae3839a2f2da5b8fa4a4dfab10009243feb105b0bf605bbc9306a058994db618b199993607676238c71000418924b7b020026e30d10618030d610a8c2ac7039,
0x1179c55834faccc1cc5e0015823883306957e2e30d61616e2e0000c01522e45c000cd238e76dc39d771674dc7b92b105f40b2de2e5c5b5571ad65c7a2f1c40038ab06ccc1ca7d02917005ac853e76a2e0001244c66eac7,
0x1cab162100b02a4297789e0012487f8fcba6dde4983503aa36ea00020c4925b4421fc396225d30000cc1a333612c2c490547157480045eb8b6aae35acb8f1c73b6e140b9d771432ce9b8e8bee4ac40024936020c49219471,
0xfd6ad9ccddb544b030061ac216e2e3340660d199a7cabf60c3339353a1940aa9b13c00043888666e401c89568f1700009e8b84b26e3390b617c96dd28bd58ae2daab8d6b2e3dd4cedb8502e75dc59d371ee4a2f2d87f444,
0x714255a3839666de5bd0901240d4db355bac00238d5cb077540027c0729f5a380a59c3e6b155db07371868950c0e2ab100040b2950347e61c1dec18008e30ca1990cac40003f880673178005b1584361114d9dcdb944f07d,
0x924dc87fdd6000b35130dcac54e006dd5bad60e6e30d40d29654a52ac4002494bb9263fc7e0fe24845221444bac16c2fb8abae0e69ca7d68f4e80512f71aa049983551b758003336f22381ab4761810aeb8009b8c344b860,
0x1ff75c1ca7d015252ae83501b36d46c5f266d1e2f8006669f006c5f926491215d7bae0026e30d1062044b860714255a38396669f1856c81202489880d0cdb1d9bb98d8c0d4ec6c5503b1007ab23af7590320440715aeb000,
0xd8958aeadd6210815bc4dc61a3fc7e12410618030a067151f447092016d1d9bb042703e9cbafda85502a0c5f001295bd10ebac001b1361211754004926be3fd7b2f52483f9bd562000cd2b10d81b3756eb05b0bf60dc5492,
0xa6917a6cc5f2593719c85b0bf749c533412427d998394fa0280c81b51aac81a873502c398780d0cc0ed53b5b27576102a06950d96500fc13c0024955d42d0ca188d8bb00022f8330920d199a7cabea376400dd8e03f636c5,
0x24000c94d896cd6226c20061b1f987077c82000d30ea86a418904a2c80000809026cd8fc002f086841875435bb200186b0a0a8199c4298253760003656c44062f8007fca4c1482a349622d4a7f34c27801929a6562699d8a,
0xb2241881d9294564c90c1a83906c67ec800000c94cd8400c363f30e0ef91c0035d86269323000c8235cd222159b2f26c1a6447914919246cf0d41b9d668137d870900a936b208008bed772280086362a2fe3f8699025dac2,
0x24241881af0b1f646c95938350720d8cfc8e00320d8edb7b706bc31b158fe1a640976b08905896cd62323e41000b365e12486a3aa1a2cab2163f6e0006cb91ac563f20b0d3642cd1aeb0ac4e47b11b6c001a6bb23aac7c35,
0xdba002188d61ae69110acd979b726c33134c88c91924b1c20c9635e86a0dc750e16810d36dc38226ba1b600347f3682a30d8fc85b6d800b4091dab59e06d67d6d8034f29ec05edb000d97231058be406c7434d906b65dc35,
0x258b216300bdbe00166cbb1ae460902c286a00c94d89b113619892cdba404ff4a820e8063f6de01b1a95003c0c2a3d5500bdba00179af6015b780043435bb7483a018fc1523500d5e6bd8056dd0012a1782f220a034052f6,
0x3480d145b6322db780e81e591bd0006f1de87f900b0a9b51e035a35de684998af51064b00639f4f757c1b6f10011866c07d46b3766d066de8003703078c33610b07d8d5374336f10007f900c6adc0002544bc25a35c7a339,
0xc8fb6ec56dd1b436cd3223c810d2c81012050ec7b6f10064a6c4ca8b1041e6c3313fc804964788fc1d37a58e07963d47aaa017904006e06460341b2f651603f7a000dbe41f7a6f1b1c0f2c7a78016b44963316721f778800,
0x65084f7a0006f18ab14e28dba127788540aac3b6e800abec242b05754dbc400356681898986279b4c2c2a6dd0012d1740d73488847d2cd978cc5739a61fe4b247120dbdb6d650e01cd125738000280593d27906fb6c00641
]
private def c210_1 : List Nat := [
0x1aa3547b6dc6f8db1aedda734eb7a1a60920e5671b9dec16109c830ac165d70971273bf44e88d0fa1b4268383e63a933e73827040030d8fcc383bef6000d59a0097c644c319b8bde81582d8579bf1f0dc1b959fbd00030b,
0x6d7bdc0000c01ea1146836dee002542f45e044f7a00094a7047f8fc6da0dc1c3326de4865daf534c0300500f6dca1d469154a61026eb794348601e47d900c3c3b9c1000bd25e0fe1f444c6bb6f5e4bc22243d06c0e005538,
0x5ec3f87d00e51a0d9b836b075be80000a01ea1d4683a06cdb9b80fedf20037b80ddba3fc7e123249b787d36c6dc0df7c000950bd0898fe1f4ded7903607002946a8fdbbb74006f41fe4937baf55eca0c7f0fa01ca341b040,
0x2414e006af2a73b7805014a744977d836070d5947b4012e24c9838bdf9bf42c2130c11ea3c8426a2950c918e344685f53ea0010920e19232400186b0b0b7bf4006f69be84c2cc78df8001b836b075bec000ff2464937caf5,
0x59b2ec6b8fe1f44836e83d073bd9bf2876d6161099130140d81c2a559ca3547b6a1f2038058fcdbcbe89281488b2acdc9928f920cc705b0b3499d71582b291e0d1c1001bdc06ededba3ff6e800df1bea542f4de844c7f0fa,
0xdf1116220f9454b39a8a23124d599b247454000dcace59e3db7c0005ed2f8903799a26e77b800de83fdf528d0680d81aef650a1800638a5064b19cb36125b740000f01cbd578af6228fa8004d866220d1212c102705f51a6,
0x92b387ccd63731f24185b0ee1967a1333bf65aa0d97a85666cd59bb3907ece98e76eee68c0ae45400277e893b7a2343e86d09a0e0f98ea4d4a4ac1df0012f4ef9c82b857caa40c3900020fc1e31c722949c80011e63d042,
0x417bf0002f55ec4537d000a3002807a8751a101bc923249b787d116604bfc0aef7000bd57b0fe240dea8c000950bd25e1131fc3e9130dc6f70f57903607002aa001451bbf6afb780321843021351ee2805ef724a865151a6,
0x291e76e800dba035150ff1f9bdc1b03851bbf4078605eabda5f6fa7143f87d12087ade5c30efdf111622253448ce515000defbe80600a01ea1d46840069bd830860901bf18783770e4910b4a961482f7b8004381de54b0a,
0x9b816f802870720ea3c30f439c0000014032acb8000094ec1805eff001295c312c06f3718785b4381ce3c2b107206543efe0012a1bfaf24260e41d0148f3bf0006f45e23ff7b8005ed2a47f9261f6bd37a37f5e484c1c83a,
0x32463a931582b34a616c1a3583986356d9acb3a11d6e3723423d416338340002f697c482224a6373c00006dd01802a40287074c3c3bcdc8fa4b36e800dbbbdf800ff2003ed7a6fcdba0017a8fe1f44837e0fcdfc84f7f92c,
0x18e3fc7e2f55ed2f87f0fa2410f5c33871de6e622c444a68919c8c70012a17a4bc4263f87d2261b90f579014032a3c05f0024a86468120889be23e47a0b60e66db0c266649a898e3382084fd267d0fa4638c70012f6558f4,
0x61f05a6e47d25831c006fa5ea3f87d1142270f5bf596074c3e0b4dc2591f405afbb2f666cd59b83f078b4c2d00016c39877563058000c701a03b7ba8d0180281b2879000e9878779b91f4960c7001b741b03851b5b007ef7,
0x45400109a0053b2e8005d842c8495242d000a1e5d2fb36084d004a1530a6c1bb0f82c1958522a00041483ca8382001738032534c8e09a4a674d1c422ab1c0cf7b0610c0e2863d90b1fbd07f8fc7d4a341b42d0180294383a,
0xdfa0d381000def461bdb7a01a0587e42d454a5430edd03c0764047d42dc040028d0694a50b2120b6ac76e800614c1c2a529000c363f21652a0037b0610c08a80f01d9011f50b22a0008a80a4ba9400dd87c1652ac294e854,
0xdfb700610c08ab81a859000340b20142ca7d7deff0368a80000b03d2820b03761fc0c004dca524b2c44a58fb6240581e454a354184045400216b86dfe0dc9633966c1f449388677b80996e00013763f6f60fa805c44d8,
0x1f435e5537b5e4dfc05902b2cb1acb8f4b331265ed9ab3707e0f169e08001855290a81981aa9d50606380800382bd65f0fe1f5c0480902df52a07e702455b8252c2d0c3b740f4808fa859150002580759ca8d0fa0d198ee0,
0x12aa546f4017c137e2130c01e152efc0013777b07d0660f198a8f259c100022a25a00d9ccdd4484b3820ff1f84197aaf61fdbfe168610c0a090b2120b72015881e4540018547de021503301e53aa080c282000bd25e0fe,
0x16438a9ce1000382f0642c849527060013723e88301607947a8d06e0f38312901ae202c054551c18007076fc1023e07861f37b83095e0c00109a00531c1c0037e5f6102a047ca82162a129c73e1c7830000e81e552f05,
0xc218384a1642416e402b103dc18004dc8fa20c0581e51ea341b83c9bcc3f8570925362406d889b01602a2a8e1200384709a0284c9e37e5f6c019d18f326551238927bbc240041f83c5a7850005631e02b1a6610b08d2709,
0x78e219d237e160017b4bd20fb7e5e0f61aeb0b6f8005e8bd47ff060007057a8fe1f5bf07e106e04bdb8312c03bb826e3390facc6c4589e121820b30f074df943cba037bf0003880b015152b8b5421cc994dfe120037ff06,
0xe1c0019d37e12e4f01d337a021038447c61e1e386800978bc9bf8d7b2cb1acb8f4b33126cd70c001c2c306df20c451bfaf00720e80c4794f485019b0fe160017b6df20bb7c00705e0f1f405edf20c40dbfb840811f148058,
0xe202c20254c8080070be184188a103954bc9bfaf00160781c83adb7278198406751f09e0790f140587f0893c003870610c11f405f0ab37c307ff0fe1a0cc1e279e1800080cba5e206387800e0bc1e3e80be1a0cc1e279,
0x4484b3830fe1f52790170e67425f860600b6e404ab510720e9878730ef1e101000e17c31c5f0c0000cc1e27b4f202f87000675c2443f0c00015033298e160036f906228dfd780390740613d0336748dd010608f2c3d0a202,
0xe87864029a403c480047853080788800dbd2f47d4bb1b43db7e12c6721f5989a4583796f25e3bc578781061900a6900f10000e2151201e040013dac8349bf0004dde044b64f0005e92a87f22a0008ab7e12d006ce66e883,
0xb1136100c800c21d152202001c4389ac2583c486d1a644618430480402a694f9e1049c50966e003b37145c1642c10187b8706fc40006fc8fa3d90b44c3607927db872760de6f71400069110a7b6624b389800584b04d3711,
0x5e92f07d7071ae371794a8708b080512d206410d34be5ecce59ba8b03c07523ac894c6e78a0009bb27b7eb0b25a1f4414bc950e202b1ffdec89880b8c6f012419b5666225f88000404030052894543fc7e10693dc4094d89,
0x97dc500070be283fc7e106e2b2ed7a8da34c0300571170127c3a7162593719c86b0fbc0b81000e2c059552a94021ad4d716001b7a5e9161ece1964200442e238b0001f5c1dbe3867030b41cf114253704188148ed5b8a800,
0x42c84a3c715000a782c2008f8df1c08423fec338a0005e92f07d0d71b8bc96100a34ca2c0cf16e2802c0f28fdbfc3c81b84dbe00164714e2bc5000105208e138b00097c6e6532128f11e8faf15000a782c2008f8e10dc904,
0xb64b47d30c50ee14214be0000300f2f6e340025f00ae2816d864dbe32109c3b85e2b2f80028725ace4418936a3c64004dc53c20d0035670ce0523f14001c1a5f0fe1f5c5f8a71597c00166ac21afc60004a69a26e78b800,
0x5461a65f0009452a09091321b2a977afa06c0540a7045d57547d20200190463d8a4040d81c71097c00c94d89382a36c400f01d3617b20020d2a063800e04184306df1fe3f0837181b469911a8be352f89601d0333719cede,
0x2104257771000081909b8c8f0a602cf020012ab7e10e1fc4887b43bdbe0026eb0d25a1f77b47e0ef2f90100be08a3c1c64152b23a5b9a4404002514a824244dbde410008094aca55dc43901000259b8198834517bf585819
]
private def c210_2 : List Nat := [
0x61faa7530fe3d7aa353c535d365eccd9ab3707a0ec1f1a3c700048e96e6938d800e364b19c92d0fb2a10310e427c0b85b88954e2c2c03607024152ba2516d509bf02001b7c1b710708438869135debb97d014230bab8d800,
0x8ad322d2da6841088b0f20000e01c1837e3c002517020160338fca825ace49671b2404208c71de3dc0800206426a954c058e3e001c237d08165948037e39c7800205424a954c058e3a0023e0580f0c1d4e1a4069aa963366,
0x2a4f01e0bcb1571d8004a41fe865b3aa106fc878c800707c781bf21540859084dcbb11d84183a016d5b8caa9015c163b00002a06147f21001c821c3636cd0ecd8f200003fc7e2ebe3c0d5c2ca4b42028125a250eb06d21ae,
0x2937c00061e0b2fc0048d5da6939020621dc2dc5c7606c0d41a71901802944ac15d5794731aebc978ef15e1544a5d0b0580b3372ec47d718a8c1d07412e2409930f7441c09dbaca95526a44bfc9d93725e4ac93921da93f,
0x12fe6f8368fa02e50d2906a0d14737e06f65b8e4a1001c39b337e1fe3f2cb0400752878e4a1000a2dab36312e24c7f8fc1fce041b8386e11f4d200b03c4e1632e96a74078438c9be183871b561514e6b8540cc6c14ea83,
0x864d8c844df0012849211e6cae1a210ff06e0e2524803601dc3b2cf61e6d66f800952bf419de4bc778af0a9a0a9bc650800e36430841248edc548c4dc1072848771f018029754760012840600a5d43f9b1c386cd0ecd8ca1,
0x2ac585f9c2029b5b5de56e3a1038a680095334c7b4b921242dc071e36a4322d6f10012fe6fa0621bc2dc5b885da1600daa55421ac39aa37184ca6f8009be0d41a4a41ff0c9b31249be0014581d032a1d60de59be02d758fc,
0x162002104c82c2584004a96cc0747f8fc990badc29082135400b5a1884baaa8a85b45792a95a4bc7696f15a6b4f786d43b74b6988ba3fa3a000145d6c03bbc49211e6cae1a212eb1ff686a85a2aa3692a95a5b4d69e115a8,
0x583794730b140c43b85b8b5d424af25e3bc5785512160ed0ca6f0ff1f80dc21385162000a6d9e06c0d41a1ae3a04908f36570d109758ffb4368ad25a5b4d69e115a82c368084d9f5d4b6f428f3d09a0df925b4c4fe9fe8b1,
0x6724b43eb313482c78ac321f83f87d161e3ee181b83829a2c40000c014ba8b080097e53405afb032a341a8342c32a48a37a3a01837f14d000e202c2a59061cce8000e13c0c30161000baa4001b0ed208a68009be03005287,
0x8a6b3cf239fb97732e75cfba1744c99ce83d02c608c07d09880041d84064cc9800708cdf8b10820624db2ca69a0d447d1b08a71486b8f458c96c006df06ce138b1082133438ba020013764f12d95053400202e051d8964dc,
0x218420901186fa1023e2900b01e01bb07539c04d2034bd6b1987f0dbd97bcf5cabbdb7b8c99cea5d08cb3967000d947d37d08129a3e2902081603c03760ea726f1a40697ac4aac6674c3ef65ef0e27aef6c78a037b90a13c,
0x1c5160e8000069c393d2830306200033a12e30f85b8be1821ce80c30001802db0f7581cc618008b464cc60c139cde941d6603159d3d5683480d20540967430cc40977be304001ab321028e70002ae3060fbe818030400262,
0x71c50b380094929a56c7c1f44202c07853c02c0f2906000e096a82e1a30c004a29504b59c88325880805a5b06c59f8eb651fc3e9be8405212981b904182620e85efd4d7bb53dedd517b354debd5630f560c1000b196f0d7,
0xcc1941b8387271e5a7931310001b30fc186621011d006c0d42027b6fc02c7d3041860009687d95360f84a02000ce59d33712e740004a494dc74c40009b820c61967016c107d37e080a2dab01e12f2a59d12d1860023e836,
0x31059c1b035e1d4a4b3800516d584ba021f859c05938608c188438106e0e01e34fa034a616b0ae10804d20600cca71633938f27a4ee13159459c003656c6421010008f81603c30753c0d01980b516d5941b0a520a704b938,
0x16304003669523f00ef0982c18102b0f70c0dcb380018659d31036e1c62005a8240a85b85b23186001b2b061f8a08002021f896c1c188016c118371d4c4001c338121096c0070e900a150b2010ed2954f8183100026e083,
0x8fc1dcb3836c83c38b3800dfac2dc438c3fe169bc2a6067c101e13a68059c0030de3e819004a4bb0c1dc40350661f4e80c30005365f8c120c41c6192c9b8ce49687d662690b3ee0068a2d010191f8a1d60afdbca3ea50b04,
0xc3c4a516df29a0026eb0d93c5349687d94443880ef68fca1d7f4aa5f41dc7d1180712f9b17210660e93d0c30003048090518698a6e96725a1f77b47e97c1dc6080040c80385b88530e2c43873718988004dd93c4b43eef6,
0x258ce49687d950cc7890610c0816403650ee8047e38a70c2481bb3661e0cca6800df83d9fe906e250ec3086040a3f24018870c1dc1bb0f310002516df7fa0026e14d258534000360708092d90b1f8bfa510fa2ce00389c7d,
0x6de30c0028bdfa03c0738854c168a680094444c6180be08a3f20838186002552fa06c03545efd01ee215305a186002544a552a304007181b436cd32231623040600a186535032004c4a626e074258a78588002cfc4ca6988,
0x7117600553450f4cc1d6f96bc59c004dd61bbda3f2250ee30c96331a660d29a6fd71030c000c121c434619a60920f5668d71b85364f29594f0c8060fc1ffbfc61800954dec05901226b76218f329a00061c9e52a5341b034,
0x708092d8fc7fa000b380b018a3e5f8373100f1312168f0c8c33262001372ec30aa5220c408600a80d26f28d404d59c189501c4e07d35372ebf6a1540a82988004a96cc0387e300310000b3a169011e03a1670011f430f05,
0x40ce229a2000b015299b8b6622063b16706c0e146a8f68003c982a12ce001b7b702ce0dc05a8f2ce0025121354a03007caa5160da3b00095129486108248ff53158ab136226c2010a91e03a48064602d4798807898800036,
0xa880591c2d0010ce218fe85bb762280e1f134d6e8f585a00030874e0aa900521650f7601ccbe0012023ea169420025410e21a819c453440016299a6206ca3407aa559c84c7cc438ec001b84aa06e02d47a620009888710d,
0xdfd2a60b00e162000b39a659a35c6e47685a0d9fea8d21a81807b8859c8002c0f954b10d099670010b48710d40ce229a200a66dc1b783797ca3e5080b85a0025290c2104925f4a10160314798859c0f07cc2db15626c44d8,
0x54cb3c2d057548188eeb9f59425790b909aa7d8b38000ee1cd520c70000d81c6fd616a3da006d0d215dc613a55aa98050c300031c588032534c8619672593719cb31a674d1c406040a819c53659502487e33670c0cc1bb0f,
0x6f529ecf00b018a3d6eb069a1298d5a04364ac226d9fb4059c000c7718c384b84751ed000589027535253b8b1ec948b380a546bf906967000dc1b783740aa3da000b9a83d863b8c12025c9d25271659c052a35fc834fb000,
0x7162409838c5401653b8003ec1f494a7be1602dc5a8f10e11d9d1f6000cc66c0830b0801b836f3ec0dc26108bb0a3e3e6fb07402c051184eec04079f60013758692d0fb34998cd821c4344192c1867d8829012ce8142defd,
0x6b21323b0004f602c0627897e0dc23a7a6740604bc2d0c0c61878580a81582caa875c1ce16800e16a85c585810ee22168009a443886a063ec0d81c28f4ee1f494b3966e25c44b8c18f1882c200745235099f6001361a0054,
0xc1d8429f40a130122ee9bfbc4004d80b01525f2050b6bb98604c9be029662fed0ba1341be67c0f9c6352e001298820fb8b1148790e659eb280b4df000cbd5484c0309ea5f000e16e2d3bb8c11231e310595400609827a,
0x1760025e1672ce0019cb310fb478001f625a00d9c88385a0d81c3374f025c4980badf1dae5a060c2182e62024b773885a04ae173e6a571ba03dae8d2e443bc6fb8580a97e25f5f9bf4815775fdbf97ee04d1e2aa97e8f9f6
]
private def c210_3 : List Nat := [
0x2488595980eb3f2a57b4bdb403fcd8c38a5c00063b8c61c25c23a8f68002c4813a1389edc58bb54c02807acc546b6c731e00d61b1652b2e422ec0005a0aea9035aac73f5004ab900c8c92a0d43a89515dbbb81662ec5e3d3,
0x1f85f80052e2fc43902ca72fc002fd4a72464910b2b301cbda5e9071fe3d875370863b71694341c275ac7130d88c3a6d6c5d8db1f64eca1585f8bfbbd2fc00202c038082b056000774edcbbdfb000484932f5bf400252a05,
0x5421313d72126211d9933b10e59c004bc3ec30c004dd61a1f66c0c32ce2ef7e85f0b7678bf03708f379878920aa1660b3a49b5522a4d4ba99536a73b4a9e5d5f998c320665f28bb000a3da000b4f65f807ab3402859aeb6d,
0x5954e29cd3ba794f69f3b5a7e4fde03fba382acab3f1827054640ab0011f15084ca700359953954c24847d3b0acd029e047a7a741da3b52f45f8001670180293dacc06c0e07328f5949dc0a9304f4d50260896b259c0047c,
0x4f6c3ef5def0ac166f630c748e9ef6e9f2717bb4f2db563a734ce9bd34bfd802132ac000558c77184fdc5f0b0a84a5c40ab00021c4834006e11d9930f12a1b03b39f27e002ec3070b0151c59672525f80500f598b6c730ed,
0xac1644bba42ac00005aa95900587b4bd9a6818bf0002ac0300527b552b301b038b1e39947b40e436431927a0980e997e33c6b8db1b96740081a1a2e72ac00252b816f8458b38008f8aa0263324f5c849881507011d5b2dd,
0x6d63f9080db206640500f598a307304c074cbf19e35c6d8dcb3a0040cdb1b54341f46640047c099be23c97e40c84efd7069a3b70cc80094aff4926dc5ec3fcbf0002ac1f510d812fc9e16e83708e6ad3d4de61ece965131,
0xb1c1323d19940084e46999001295feedc425c18cc800a52c1ec70580a85589499906e0e023cde8fac3c4a80b0181596eab68f8aa1861ebc980342064b59ecff251b25b64e1c6e49c90ed5da17a2ac00147b400178ca3eaa9,
0xfa9dc2c0543329ec05a7806e11d87b3a0b21cc4bbae3320018446106e19839a8f0169ed4f836abf36c1d097126d41c99394ee0026c0580a86653d80b4f00dc23cde618c3c4a8590e7059d747a2701019f9f60000daafb0c,
0x8f4ef652ca740d7e9fd80040a859092aae0c4c36e4dab1cef4004a52ce8176e0fc4ee0026f4822727d8001990180293dacc06c0e07330c595c854f854abf6381d58fb207d903200868b9ccc80094aff4b3edc1f87d8001f6,
0x1f9918558008f484ddef06c8cfec003fb01802807acc82c399651f606e11d879f6000a3da07213ec4c1594da0d60ea381f6000fec1b8479bcc31878950b21ce0b3ae8f31e807040510cfc0a138554fec0028f68002cfb04c,
0xb1e9eac804c0751f1a800ac64b33198e6c6b8db1be38c722ed03200868b9cab0008b4e05238bb0002ec618ab0c2180ab05b3324a66c0580a87d81b03861957d47b400996381d00b4ee819003fb01403e3906b426ab9b6216,
0x8ec184301560b6c30261990a819a3089e00157ec703a6a06642c1f6014b30732cab1f6413ba064010d173999000ff61a0ff1f8e15be0fa4ee0023d3bd91d298839f60011854f873272e4ccc800a52c1ec70580a92f954f21,
0x5bae28ec08f7302ac00334ab957a493600064a69910624847a99c4294b4d06f0e47151104a92168f10c1c9156c42ac0009e0560b0d2c5e1626a4152cd1b436cd3223a3c20c960ab25a00e6ec2d1860d81c3374f025c4980b,
0xbf575c050394fa2c4000c325255830ca194b29d035fa01403d3ead451ab6cd71990013777b5d22ac002af560e1c9f06180092534887583954124588009b8c344192c102184300ab0920f63eb0a6669f0058540cd58001929,
0x51eb746f0e43b07d858800abc30c248c30004a6c4956b14664fb206bf5112229233ec001b292340a49221b604246d557cd301c7d8004929a4818cc80016266424b34abd60db0129a644189211ea67296215341bce2a68926,
0x34a889ff2939b20a4151a4b109fc5585f0b62c49633925a1f6e91563327d9b28c340d4cac4b60a676288f534884e286f0e44a71122192113c001029246c07d80036540cd808311e96d108908de88830c000c30062c40580c,
0x919118d527700134a52afc1b6462251560000295447c0281313d0b10012a10071b1560e54380a5504bda887d124cc81ba7967c4c05580094484c909187425842cc7c71825dab036080dac5580013c3506ad5859b55c6c0d9,
0x20ae203ea773a0d5819a366f0ef40003606b2aa5300c4ee00294b070b0151c58ab3529dcd303d07312949a0022684c90f1b88ce848c059890dadc622707024043b3e15600252920230df9498001625590071b91a46089c48,
0x51a0d53b8004eea34e801009329d3b80094444d09921742ef48c3fb8060d9ab09748ee31bc059066e20e807d77a002556416fe02c06033074b1b8430f3d21e15b40300111a240e71ccb1c08a8f58c0e0d5e417f60038da00,
0x87c905099187450f52a0e788e2ac004aa8fa86a020000160300828f51a0dc1a8348f81603c388538c3c3e865674e2c43c030011288992123111a240e758e04547ac60706adbdbfb001c6d001057101f53ba1a53c030084a6,
0x7a0f1a03bd0012a100262072a1c052a825ed444933206ea3d9f1304ee00251213242e842cb8c12e241ab34006c0ddb7a62664945310001560a8d24a877a6993bbfb807010248360707414787d022e21638580a88007cb8b,
0x5521643a3a18260020a837664945b73702430b40028f68002c4847d7181d02cba182a001aec05070a3da036d0164c07ea3f5f504c0036f2424990d0fd8fa02c0630480a002694a52ac36c0544a8f8aa09004c01acca5488f,
0x94a801ae8fc80adb41c2770002ac94d327114d02c054a66e2d85277352ef50041334c0e625113426486233a10b2e304822985a4808c4496d689c1c33e156001aeb6f1f40e22433e44f0b40041385a0e147b400162409838c,
0x48e459ab4991631c00041507a0e654b66526df87e11685ac00c40104f70540000b0229ed8100e85a001de837078d9e548fc826805d08748fa02c06010600aa08b00d5f7b6e0a8006e0db87f413000a3e0a80b2529edde800,
0x8fa4a50d33edf69123800077a0d81c28f0171d9aa3401124a5d148d426ef4003bd06e0f1b3c1377a0020a836070a3c058118ed1c01e8396cc59c7e4150011c1a01298e000048130718aa42c8747431d80027a07459c7e363,
0x34c0f41cc7006c0e0e828f44a1f44900b0231d99f3321269126db6a933361469a9098b6d979d54210f9d0a1377a0000780e550a2097cd8000bb577921932002380376cedc07e0ff4343fa3e80b018c123800051e02e3b27b,
0xf2a71d0ab440202975ae91f53600000b0232843a0799b0c2a380330732a543816014aa2380000a9055c41299b000185033952d980b2a8014a1c1d4ac9463fa380000a81a14ec150014a5838580a8e2d3b923249055003bd,
0x48ed523b0008fa1d03cba1745471c4054402c2b8d8332471c24c81151e0ddb38fc9b11c0003668e03f26c4700001f444b3706a0d23e33a10ee2c344150224ed47cde06f47000129a64e2299d349b400201ac858d284f6074,
0x506ef400036616159c630e12e24024b5461a0026e30d106890408ab77a0a8d24da80760638036070a3c08c156140cce807d7111d90071b93248c5580094b1da3b0000cd0560a800716c28199d06cc1f47e3882cee063b039,
0xa91526a53900c8c92fd93e28b418bf8006812931909c20edb31be36c6b8cd92541a87512a2bb876e2f0bf8b37a62cc0027b5da12483ca48e00002c87374300c000c194a6a4264d242ce843986b718c389faac73e0f40512f,
0x6f0c06a4d488ec002539264aade42604250ecfc97c700000e01b83c08ecc849253716d3d2ab706f67f9de800183294d48474a53494792342c02c08ba14241ad5639f0155004ab3277a131c5c701660f59aa8301b34cd8adb
]
private def c210_4 : List Nat := [
0xc8a3f5c384c080cc99f8959b00025134f07b1d800092120c3520b326809ecd303d508036382528ec6a62544623048514afe8904bc73b3e9ab65892d9789966476d9ab3707a0f8d233c33a0bb0d0011fa55076242e42a520e,
0xb2d578731af88d3548ad5c000b5224597b315780033f488bf9b580a20b292ae0009544852ac76a9e002539262429563b1a98946986a340275470264a670e02807a4c1faab56a2db86a780d8cdba9c001994a34a747000335,
0x7439f03b05acf6e8a0e25413f06dc80cf41d06aa70006804e84e583895472b004c6175703492655b2900555c00046090a125fce84050760b51e63d04cb060022551c1a8132ae126948e14078fd5b70d4d8d600013507b55c,
0xa75a0aa7036092c2d9ab546ac1a69ce32274ab69c00aab960d0751c7000eb1bb24c6d8cf1ab0d001570899215f35700051c0980ea5232420a499b62f94135700027ba9c94aa79a9ab86981ec4a509a04899214259fe2367e,
0x77a6a42393f51ed01c58112754eaa7036616cd434d3955b4e00555c77a0013dca724c4868e04c948e140500f1f8ab56a2db6ba78035a015635380035693c0d9aeca71f8955b6837078cc9a789277a001dea8f01604586b8b,
0x6641305983d092a1097b8b66b1c26c54a41d52581548166001c80646497ee6c00027c516834700004fc598b3000ef40580c51e0f3228fc1fec19de80077a0f424a84c8b29c7fa558e0d3e6c04777a000492418e0cca38000,
0x330a3cbf80b2fe0001b84761e6600028f2fe0f54212f67d658d7597b3366acdc1e336678cc4172fe00254b7e61e0581d2842fe0026ea250fae2201b8c61c25cbfb0d77aa5491a1608ee854786b42402c08b9f55825405540,
0x67c4be0180094a5fcbf80025221dc58540d10558401106ea3dde8000ee1cdd0b0d000e2201854718e2c4ba521205fd0b3a10d61d1cf8956640dd4780b554ab89797f0012a0d493f9a4558d3225894cdc8c21206d121d0876,
0x230848899215fce857d00a25e1d89933eb2d65eccd4e0932a8d4c48b3566ece41e83f67468d1aa3400241b0f0855380043e89435e6c0006dad747e0fd94e0d824b37124905992f926500c1d0426f320c7d80a5fd05c00288,
0xab89450b370646868598006bb2987fd5c0009894221a26320aa700027e44c90b7b27e0003b06c73f4680013f9b06989f80094edc128a620004fd3113f000a3da000b8e069a0ba52a34859d086b0e8e7d552ae25f05c004d8,
0xcce21d087e77a00040882672660000917421ac3a39f27e02c0828f51a0e01a5019524f0bf80055caa89793f00147841881166c35c609777ae202c054716240bfa0082e0e01bb321242559bd1a330c3da883c0804fea700c,
0xaa56b5dbbd04c698c0028f0231c163d4e07a0d184b8141d538004a902ca101ca936fc59e25c3e22c3bed85c86056bee4d4826d72aa4daea956b5c83ac7a07a931c00a9c001b303d068c25b1a0e82e000bfb0d7185fc00054,
0xe2ac25073637003f116000952d98991361f91a9aa16707298c004800e91e1d11a64b105c7e54e06f3783626307a0d2353096704c9074d336a8b22b22c0012a499284072a4dbf28787c02ad85c86096bee4d508e172aa8dae,
0x1257142c5aab8d6b2e3a2c01604147a8d06e0d1b3ca96763f09930054e838bf800458e30368738f0f419d83751f1c131a2c0000cc1a3097a0002548168d4aa81c8726fcef1dd20d16aedd318001208b01b03851a98c24833,
0x8f0899c41a6400b1e1f49923048e1ebfb1dc98c0025010ee21004b75dc36890c3e4a0001c633a0ee1cc3ec787106990043e5dc485280000d1055de8110eea3d8783745800252ca818248c9221677ae2cbfa500fcce5c4225,
0x2c2ad1280000ec1dd87dad0011e240074ac00019d33b1255380000b022941318877101610049924a48c8a91987b05d63ac934c39a51447426484b0caa8f46e5318001de39e23c1700128a3c2137f6001c633a0ee1cd8687d,
0x20a341adae34d0f962a13226485d13a1568ac513083143a742b2d967337b4e483d327952a2183d5a6c9969ae371157b9241ea3ca261ea000fee3c073426c3d75a181f8479b3dae000942405600e8868d34b987cb148c1ec,
0x4822426f03751e045281a6092b1d4201655a02931a9541cde1280006f449890ca68966dd318006a989b13e28c538a9bc36142d2787e2ee7004852800066ccd44ba2c001bd91638b4c6a3c1c037a9c21dc40584016b52800c,
0x7a0a55072166f044e1f4a234c2ac004b75dc36890c3e52a001dec6a716f4036b8c10ee210026334c1261f113242bb9bd923231265750144c6002b03fb8f00e109f2187d2646d123e3698c004dd8fcc2c3b0770d2e3116092,
0x6140281ca873d400146cdb01ca782a056554c2987816076a3cbf8006931e0418669b8aa83993202cc3d99a8f0762cc004d9058696c5d8cb1a2ac5982a3496a66d5b13305fcf5033068a34082504c61ddc622c10ee202a200,
0x2cc220496931e03f06666157c198b3000cd1b34a91fe3f05997f0b6815bb84551b36c9b0b3001370418972fe115bb9083d4a789498801c035c5011274aa84ab020ccd1c8c398326194b230f83d08ccb17f0001602a47c,
0x2fe002540c1246490308609422cd0b4dc106d24d3049668d9a548ff1f85fc22b773d44214f12931003806b8a0224e954895604199a391873064cb215a39b079f4194166001469d001c1f54f3300a8804d255f96c0e54997f,
0x1660a91dd1e0fa1f894cdd4f6184301cd668740ca09710e94822b336cd2a4bfa05b5addc1d0fb6fc2cc0004708812547b370222253d34a0987340033412e21d294a92fe16dd23ae0cc650003070a8aa5c68160aca3d87846,
0x61e6500005f0b6c21c6b8f0a83040019894a2cc0580c020a3c6082a08c11d1db340fa21c444dd0c0c21878540ace3459800950305469240c25fc2403c0694a42da16562c8c330c1000d987f8fc600c10842936ee100bf800,
0x4a00001f03c4f49e0089ea0007a82f85b71e221c94160e604230a7b0aa112afb0c07c154004dc60e205a48474f00453d03e666c28438557247a80033410e2219983e4f404460b073281802a30f71a158ca00071ead42b05d,
0x233265280009bbbd83e82a6606500002905c8ec3e87e4424a4ca0550c2180f552966621d31d5f0889ec058104f105823b9369223911b474a0154000540cd18531800abe1102027b64602c060774f0b1541b932629e9639b4,
0x11c2487fb473a0dc8203080000e5a38959bc0ed4780b528c1c94d327154ce9a308000a7a5ba0060e001292446e8a500023ba3c1f494887110ccd2830761016dc6a944c694000054400e36470564a4c3c1d83a51edd005811,
0x2825c1dad290013420d8d8b2711ac94dc000ccdde8920a8e29de800b5ac3e3c07393c00199d5f4820d5b8b5f6e43fdde80071424850b336940d58628d07604147a9f022c28004dc106891a4b08666c2843854416e29b8b5f,
0xb5edce6e20d6140012ba106c0dd07d0fbd975a9c06ccad7b5366ed3d9db3f686d1da56b8aa95a7b8f80c3daf001089f118ab5c001b9b75d9643c90ecc324be653cd4d9a68ac79b9d9d64767ed09b886694d0579a4fa6e000,
0xbaee29850921434e83320b6954e5cc4785640d69c6d59b626099b97b5edd57d1216140029a200a674ca4cdb0246465b9dd70012dd4a8d8b60002533776ec4826e000714c28490a14a6e35a509806aa376a93372e1adcc478,
0x3576b56948036d7f40033310eef59c9d044825c1ab90bb002c0601051eb1941c16262c3d639b4bf8001645d853e8038dc994a376000011262a3d6328536d7600034944c1f84189b673279ded8e0760e947a8701604405569,
0xeeebb620006e2d7db90ffd040006c9d85bba040006b426e5a1f0d93b0b76fe800bf80e543dfd01604147c16076c3efe000c997f5005fd0001f43f45c673170004b6b604808c374c98001c529f2680440a34751eb151303b
]
private def c210_5 : List Nat := [
0xc680eed6b0c61f05839ec5a90866a4ab4a96194328001242399cb47107b18004a66ee85f628000cb8cdc6aaac644cea654d7685d4a094779a1940033377ace4e808312e0d7412426c0ddc7d8ff2008657f00a5064ca41873,
0x95db03741f43f21f4413b092400065aa0046d69254329260b0730ef8d1a3bae26619400083136285cc35baa55471a00061f20c1d93a01cac83321371ac084ba496b6924004a66ee490903739993388c8f98876b40028f,
0xb134cec55347141940580c020a3d46c1606ac3c1db3377aa0c4808e262ce559224bfa194006c4072a1c056c60ca0d4e84db618a344fa531304cc1db4772ea3d1309b0d6e6124b739988348992194e648d119c7defa4ad065,
0x1804183304dba924005d88fb201c98774a0001981a4069bf546d5f0c2181de8100a8ce5c5224bb0924001012269059ccdd10682da4d5f34c0d11da212532d8ca0006686503086040c940151a4b10c202db0a34d172fe532,
0x13777e87d068cc12480005411d1da8f0fa4a4059cd4f673400194d04dc5af8ff1f892494d326614cc1a534dfaa343086077a041c5339d8c20c213496181242dc7d3280012487d0fc88443b399bad25120610c01252800b,
0xd0444dbab764b06500047e61c1dc2cb89166002542576cd2a47f9320ca0d41fa876fc0287d4a41560014681026d36c2d85c712aa42b05461c194000aba6f4d82a998166194e6a4940c6501983d476d243f055000cccca194,
0x16620841b491660019989110e241a4b30106690558b30c21810319406aa34082490b727a6db090821510586650ee29cc35f6e31e005133125549080ff42cd42a8b06aa0924003890a8aa58485661e10543dd70289240034a,
0x12a18730e00020c40b4977a001872571572a5b02501fe3f24f3770760d65006502cc380034910424511a5093c10543b476100d5853763823fe1f1f61b333d8700049c90dba30a000a359b933610001c4b8e0a8940004dd,
0xd71e1945af8b8001b9b75426460879215f3346555380286e69cdd753b3429d219a5341687d0d148fbc0034a51c28408b8abaefa40034910424511a5093c10543b47614c21ba8356ec49ce08ff8870f9b01f61c847a211f6,
0x4ae249b03747143fc7e0fabaec1008bef000e2554dd702943c0034a1433782083b50e029f4a8e016fa4002500b72782083b50e02ab4c5c06aa39f480b8b800146cdbdaa0404c1337d2fbd2bb606e83fc7e0fa608046ebb97,
0x40a3fc7e04160aa1dbf0160143e832ca406a1940030e3ec26d878821229424f041076a1da830a610dd41aa576eed807f9f6001172dddba7d20d5468107de1098630f93c159c4b0f000a1c0550f0b727a6d83b1304cdf7b50,
0x53f201008ab000cc0599a40c2180fb206950195a488212288d2805b93c8142083b99ea1da380a6100d547011157290e08ff24f10db31ac1ee4796837ca7045e9cb02a744cdc686500090d2737e15600055a574a12a5b349e,
0x66819414b300fa4a4438886660f860b8e72298c328004936e43287d0fc884948889bad259b8610c088c1fa8768e02855a06614dd65b581382801b04a41f80d422b048c602c328009502aec0cb66cc7047e30494802c08845,
0xaa26d2d1285aa568c97bb387e28278e89d11a1f43684d0707a0e99a182001632b51ea84269b7c264121428c10012d9768d41ec0461daeb1f82cc0005d56a0465c2ed3b24621e8ef1ce78d6832425e4c0244f176628055800,
0x3b0770dcc47328002544cfb02804918b32307d820a87183c41b18fc1fcdf177848028a146080067137b1305dc4ead714011c52bbf150fe6c67d8002870142ae6f393120306a8011970bbc7f363c558a714627c4cd52d0848,
0x692e269a05a0ad4ce992c8182904ca287082ce26f6260bb89d5ae280238a71537840286e4c8c1000028ca10d406de1b0a011ff2640881458cad554a8592e770dccc2328000ca35f6e23fd00db02472640881458cad554a85,
0x7023f124800c547ff14cb7c5045b13e2666ed5112892b4212269b93b443d517da387f3c744e88d0fa1b4268383d074cd1f6000b195b1d81bc3d61a8ff1f8c1a503042461207f5605de804ca0009bb1f985a251042482d85c,
0xb0292420a870144bc0a3473295400b1306167d9b18fc702122b020196e48d77aed1fc65000082122d41c9d51143549d9b0b000b195b194406811c0b050906d091d60970804ca0009bc24898b3790589824627c518a715363,
0x9506502dbd0ba4c302a066082e2a3c28711c23d0b00a6a133ed084850a4c54fd89b147da3d249aa168aa8da3b4954a215a5b4d69ed43bca185c0b800060aad108249000874f8cd03ec001c4d340b015299b095534c82b2c8,
0xb446ded25a5b4d088d018aa50304005344014ce994b793248d8780061216de830c0cc82c20c786bea1d0b0ff1f80298330e000e269a0544014cd54d325912dd630de24639618c991f805175ae9230c24003756e244cca000,
0xc0224b80416193782da9eb541602a5a974aaa53d13118200143b476105c00033034962019b331821843017040c6518701161ee25c529f0b62484708fb1203de830cb14199058418f0d7f413476a08587f8fc4ad68668442,
0xaff22778580b0960832800b6b6d0510010044a2ab5b313c0140312aa6a154179a70560b66cbbd0ca10d458101820a59807d0fc4a5a49ea666235a38414f40453c04850a4c66f0600bee442a8001821f43f5ab2533759b861,
0x6b8bb65c033666d7d2034918262ad084836968942da325e4c21fbb376428278e89d11a1f43684d0707a0e99a182001be3244961367a98a00120a3c84809ac90608009cc82826aa99ca4bc51000249606678d613c00001004,
0x7682e329090a1498399403c4218b0c0001f43f1703400014f20196fc41769166b80cd99b5f480d24c50a20902ad42bb22602ac000c13a61454ea0196fc4091b5c862bb4199da666d7e732401820014f20196fc4091916,
0x372766260c1000058982fd766ecacb8a144b6659c4d3c4c3d713b29b4368ad1c3fb3566e0f41d334c38004828f21210532955389c986266a8304002870143050d8ab3a6144d0330066ccd864e6104235d94ee26018d540ab,
0x254047153bdc538a0559a4442cc0558005902aecb0414f40cd998c13a614587329090a14983b20fa209864e61560031385cc4d3999b88261c0014f20196fc40919166bf28d77cb8480471a48c161ca155484837082996ce6,
0x99ed58c51161560004f0ab156001b333424887267c7f44a4e9d930e0012963da166180005587642d2966784344a35945b6366eb225be2ac4c3e0e0a01c533431400ac4ea1c20b2b0a21354d0c10011ed5a82b086ff945b63,
0x55a4bdd43aa120c380009e182304003666691fc8311e13c95c06c3260b109a48d50164e86f0919eeb49999ab3140015a80b61c10d45b63c558a7140ab2534c9985330674d199b9911e4c14284865389f1333767089441041,
0x950148279fb912c30d382b05aff8953bd1561dd0b4cf44a358c5043516d8d9b810c5589b14e28c4eca6d083c090ccd428c12534c80700f6614cec4534b136298704d493688985a3b4910ad2da6b4f6a289bbca182a454800,
0x4920013b2703480855c2c858c378c50004ff288159a56727438c0834480d86d8d49ffbbc2904f15602c062b65687e9093651820036fefc9548a87b1228762ac000a90f61f110128522a4939ef0692010953fe15200032c7e,
0x1a93fc2904f6182ac0582556cad1091fa6caf4000044090cdd94b2e12e24c34877754c300033a1824b80157fb009253b270349bd46a5845856086c2226cc629a482503c939404b606a40e4e0c10000acd2a6ddde6906a2c2,
0x34e0ad3b27f3484bac0cff6cc7edf480067220e7f9fb6ccd94923d0000305e8002afe926c02763480d019ef57089bc6a584030b0ac12c71b0366428e4210b1a2d4b702c42881ae61820013fca205669524b39e3020d120db
]
private def c210_6 : List Nat := [
0x6cc949f4800182fa5f792e0053fd249fb4ed214d2034067bd5b1a024de350841a7030b0ac0ac71b23922d2c6214059730c10009fc159a5492ce78c08344836c6a4ff0a413cfdb0c6ca4910b43b1edbf01280b56cfbc003d0,
0x16ad162ab60e61347232658e0e40c27c7a0000d222166125c002c81ca38d6345c21115ad1da2b433dd9713a0ee81633c5c00116ad18fdb4529ed08459ee2409d3335020e40527d8b8002bfa6db00692c16f5b08fbc00365,
0x52c6901a2c234b308fdbef7080093e49203042563caa1c802d630c1000d964f4c20009ed3680b005c60d2c97660a59628181c8b1d4b00066ed8d23c9e0009b6428344051700033a7a0741f4bef005c606c9a592525e2e025,
0x8e9e405a7b088125feb6348e83a7984d424ab24680a2092917a84c0229e9e800093c304220474f69e405bd0000ce9f48c10002a49680300c30510128dea69136a6c0562a4000c105a69a2f3391068927f85209ef401e849,
0x5209f14578f4300037ca8264ea1644bf790e6f00066425528ba095950aa0b3f6f89366e8008f51e4264db00036c6a4d22490ecd8adb87167ed04d9000d986092444b349f48004da009e822525a1f63dcd26604910b366,
0x59b4d6c6011a6d6369bbff246859d084d424ea449bb0a9483aa4b02a91128004d22ad1286b00aa80461093a10a413c3b4f7c8536c1ea84261431de3ffb4083acfab27fe00181d48a9352a6f3baae05c4545717ff009343ff,
0x25f432a2bb7a1e001b1a0248e83994ab375c0380787309a84956cd393d4d69b53773e2559904c9bc0f424a8466a4be4f00068129319107c66db31ae37c6d378002cd34c350750f6681b7168d8e260cd64f00093d6781b4d9,
0x12acc82650f9bc0f54200d25f43269b9d362b6ecfda08719a0e96678ab8dd04e36c6b8cf19528ab6382ad55f2b0566953d0000f661318dabe0021f10782f4a0a09424baf4a9400079f00a000b6a500019254107550d42544,
0xa6ee7c4ab320980e941c9d000ace4ea0e93a0000718856683a250006caf40018042535663da736619a8d2d8bcd2fa423a8fade02e252259a449091a1693d6781b4d959b4d6c6011a6d6369bba109a8495639f99a02aa0093,
0x12e24d23d3539ae069b1f9a6eca586869755364004a570c4b4fcb3765cca44b8930d21b5d549e0007411292d0fa19652c7b4e6cc2691fb2483fc7e4a993a0380f27b070ff547b812ce05923a0e75c135092ac014bd69ad36,
0x4fc0024e84793d3649680366e9b53c89348e02dc0a7b3f2c31973297521a64e8000cb1ed39cd99a47ec7f8fc4b6e04b3a4741ccddd707d09a849982ac014bd69ad36a6ee7c4ab320980e941b3525f364002251b236d9bacd,
0x4f4061650e61d4b335b98b8a514c8318b0016607d9f8d6d65d7c6b5b2d9f75a4eecf88fb3dbdc7ba62cc58004769d843a3734cccc1cb7e4ea3e87d80a998a0a4f00070c9e4fc80b9ee9ec9d09006c1153b3335020e40527e,
0xdf8fc2449dd278002734da00d3f00094a4b4018064dbc6c01556d5d55f57d58d61ac7596b331611c222794f602cc580067425d3f5a108c62e4ba7693c69805da259a9ed645a31b26da2d18b0006941b2cd4f636cd300c,
0x41d4a0004d260636c8b2d98906bad280092e8ec43b330720e93d01151eb1a9500c0205fe693031b236c841165b3120d75a40009ed641b6a540026c9a506cb353d8db01607a691fb1f8ec18020ea500011da7610e0e599cd9,
0xdf0fc2449dd1280033a12e94a54c9eb2d4a09480e01acc0d2d8b06d14e9ad8ca6d6369bda53f648dd83a18948390942d85a001652cd1cc3a86dacc8a765ecc4530014a2d21a5b160dac627bb1a02c085a53f63f1d8300,
0xdb765a29c2d0010b42384451f5bc05a7b252cc0d2d8b8954d6c6011a6d6369bbff3f648dd084d424ea449bb0a9483aa4b02a90ffc004d27fe36dff80059a36cd34d23f63fc7e1248956582045370a0348c212dbce8502c4a,
0xa87a447792fa89a4228d0ca8b51b47547d1afc9ff80059a69a16c4a08f4a1be59608114dc280d425b79d0a05894000fc244558e7c0505ba5d4a0004a901c03559c530d21b6cb3268940013d80c016a3d820472312a549afb,
0x93d278002cd34c9d81b27b0169e4238466749e92901893d14ecb44a0011edffa250fb349981fb1fe3f09212334a0da25535a6d4ddd084d424ab1cf80aa809104ab0466402c0884c08d43dc2b7cd266981cd41d2533a66a83,
0x51bb203b90e8ff0700f1a294effc0027a0980df6428f21c02d3df177a00013b27f05462c000a93520a817a7e0044a2ab45e33147841a247a127756d57b3c62eac3ff25a00c0344a34a9d8d349e089c394b0a9000ce9294d9,
0x7a040c19b648fe0dc0b28f7a00006c1a5e3662e2f90120a0f41c9d00facc01547e4fa148278770151fd932f802c1355a44a000b346d1a61a9c6e2f90120b63a1b8e659802a682f894c052c7d91b2564e0d98b7a00a819c7e,
0x92e62cd37181b1c6e2f90120a0f41cb347fe0a81aa7d94c029ff8004769d51b80a6c13417c4a621a051b3ac736effc0044ae30ffc6d1a61a86a46bf1b3171f8e0c5f2021dec74371cc3ab642c121a02a682f894c3e40a43c,
0x1b03664f00e01ab6d3e0e30731113e92121c498052f593c0023f83d4f8ccdb124161c135cd39811f278000d51b90ca4e8007a0ffcd2836e303686d8d4e3717c80905b1d0de2500b94e9ec8702ad90f400028f5ba6ae25000,
0x33e001868730bf1e6a30008fc14827877a511fc1e28f0174b81b4a724243b23cbb1a94a00028d65203c2daa6a5c0000700d51abe01b00c94e484874bb1a97669400092e8ec15588a669fe3f589a68698278760ef62a4eacd,
0x33e692c4589b15275668da1a90c8cf8006bb9168f10120b63841a24a506a5668db34c3521b8e6894b30052f894d4e00b58f0281329cd916854eac9095b276520dd9533f51a3f83c6804c1f2d19300ed4de84e0a548dcf9c2,
0xb217c8e502cb75f2800a3ccc04187d7a0f94248474f6a3c05bd00007419a4d94ea0297c4a602811563a7b1c802d6ebe50011f83b0773f7248de83d093759e80006693644bb266a21343489575e6f4003d02534ca4f1a5,
0x556134273e5a500017c4a6e421313d5190011f82904f3f7288909fa1f4f9653afe0153438bc9e00003005ab47ca0024b98b34dc606c0d9e3640482bd00551f83b9fb924439f2c7f07a125bdbd0000f940601e94ca341abe5,
0xb480017cef421d6900049e944704801133f4dbdf2836070be69700da8e001e81a5e30368d371b2024164f1a90554a147d19016029660e6595c853d04c70ede47e0fd074bfa369f87a00001c0374f69e80600b5f0c180a1f9,
0x6db1e8fc873652a982ddaf00043afd5a8000be17c900b4e0023f05209e1dcfdd4734cb346bda62264048aaf48864387cb6f59c0d807a8da8e002d200c016f954784d3f40e3835d607a0e5935a600169006c7f0920f5155d6,
0x1fa7e65383665216c3486d6480e91633574024ea3000b5e03005da851e11c1c0376de4157c6ff01a7e63f873a8cf940a04e557518005af01403d662db1cc3b6270ff1f64017f5af00169c06da894f3441b038df1298829fc,
0x66803806a8d4f86cc1cad764c4e826b98b4c002d35a492403005be521a7ea21ccc1b83e479adeb480013fca22427e9f2b9594e16c1b03865351c0051e47620d121a5a8e6a5668db34d5188990122adb81ba8f680db405a3f,
0x7a00027fec809e43a53836618741e80008f69cc9445e33067de8129a65518151a4b114ce3f589a68148278773f762aa39a6b4844c8accc5e910c6e0f91e643a225af94e126d347f06c0394699f00003005adeb5e00024c7f,
0x83833cd10c21a7c39efb3a12f690003d0a8e0a93d838a320281227a098e1dbc8fc1fa7e41d2fe6487e1e80009fe13cfdca224329c1b30c3a151c0026d570692a30009110de2f9281cd6399c8837a06a4152cc4f60281c519
]
private def c210_7 : List Nat := [
0x94cde4050394fb690003efa8c882a300091117c943ff07a741ff8003166978c0da1a9c6c80905a8c4a19c8837a003005da894cbe183018b483f0fcda60541313d3d00013fe510523f4f96d300086f17ec758fb2364ac9c1b,
0x5ccf400019f00401136c88348fbf7aa2033e000cf92d006f40d37181b06951171b202415ffd46250ce64b883b4803005af858a060722c733e002d202a4f6124e833a08b36653275015690004ff09e7ee4910e94ec30e8045,
0x20ab0ac20d9445609a4c855c420886cff09ef41f781f04cb8d639031c8b996301633e002682801ba0d5f781858f228dbbef0009c80f274066d8481ae60400523badd5aa6d5f7800314b20198341be395b0cd058c40c13021,
0x73368820da1652c9034da6000b7d6410120afbd715a40000400928b56aac02183f0ee1a5933ff00037c6f4d089cb180b0154e8b1c218eb1ce9c96a01a7de000cf82f34e0ac16bfe25c0080257f4d9600d26f596e35110101,
0xec1dd5932609b698005b324d3446f8de5b910808da322522ad12e6083684073245161341ab2db66002684a41ee37cdbc4491443808c3e5ba392d98005c40353a0430669c999b5f01e43886cd11be3796e44202a4c2d1c8a,
0x64c098000df1bd3422745b58c09ad182158f6893a0eb1cf68421cf74e44c00d3335aa6b4130008fc14827bffb484a699330a676229a589b15698899158876cc07a8b5b210c1fdea6689d14381c6057a6f45e7bccac09d399,
0x2c6aa605b90006a513349b6a00162a8f36d6d0004d094c6e6d980094e9ef8712121c0aa5136020d69800273524a44179a777b2c46a0d544125ed312e008d256f8822024167fae209e099640100249c95aab00860fc3b869,
0x1bf6ec0027a8f20cc28c7f53e05900af9944486dd00051e0e37e71358a378d5c37b720024bac8b4d6cc055b5b7236c6a2d486e39ad3000b6804563db90547353d1ac07530144016b72001dec7e50ece68f07744a0ce3fad4,
0x760eaec1a9054b528c80ab4c00143ca2014486684a7e2f760005b90236e81d83aba40a82651ea3220c0546d09a139d0b2d09f7480047e50e13c053249a1298349b7652b1c1b713ba40013d02a8fc1d83bdbab740021bc4e,
0xb980e01b5cb61ac9826869742ca427da600125d9a23b590b1d1bdbb358d81b390dbf4002dcc975916d2dc8008fca1c2904f0ee0299347f5f01340b2b4ba4002d31a5b17732c65cbb1b7486d8d486e3987544a86a046dd106,
0x9a12997c3060796e6e65cbbf46a41551e106c363fdfd3657f239edb0d20e5935a6000b6d6c8dbbfa000769b25a874112dfc00174946840bf40024bac63576ee2790e23ed82dc800b4c6981e839ba40aa8f27b1076e408dfa,
0x9e1d83bc7fc8602afd105c68040095fd560796d3000ba52997c03abf40580a01051ead31a051c852099a038bf40016a0ee3c4b1d55811c860001adfa26cce129b646ce40f2100052abb887634001c6c82da60200480628f,
0x8fe0e41d00d01cbe54692106d28900b1862c147220006ba0a8d20338fd276195d20ee3523f80d5f2be26012121c028d543e5a8366fd000b4c44c80c8ee366906d4b6b4c001b15a61b88906c0da6734791282a3480ce3f052,
0x518000268690d8acb3e80051f1281d9ab1b732a6611f23ad9f238008fc14827876c880f01ea8f6800472380aa812997c130a18ef33ed412f3509dbe440017619220109b38b3e80050e0e99947912a13556ba027591c005d2,
0x780f547b4002391f62596074cc84aba0728e7c9d20155b11acb9aab31121460008dac900504f94ce7c26095665b100004d09c1b33ecdb01f91c0047f01a0397caf8980484056470239f5932ac0720e83b28c8f20d828c82,
0x51b7f41a9e51d8ac16a00b014be6531265180014610524cd74151a40671fa194440ee3786fc7fb5e0357ca8c000a3008012018a3d7c03c01b1fc3b86d566a30005fab15626c451e66020cd2d8bb99632e5d8d61b910d4a8c,
0x35d28db3ad60224486f4cabf40012103451a03e670df1ef3448743e34a39199c425ba906d1a3fb453ded0dfa0011fc0680e508a36fe836366cd199cd1484439b0242000d89460dc448ce68f2250540ce3f04f0ef1fc0680e,
0x3669080024206812146b2901c1a42daad7284cd8433548290800644bf48906d339886895208ee66cb501980a8ff2980703551b7e8004321a910efd5fa0000400628d94c0d722000bf40ce3f80e51b7f41aca6014a1c1c83a,
0x6623dda62534c946113202455ae82a3494ce3f49da6813c3bdfa24db16194441be37ad7ca7484908002241b03699cc3e482952c6b36b180cec5c7f01ca36fe8353cad2958039022c9b3eec5001111210338fe03946dfd,
0x56a4c1d93990fbb1c002013feded94848d8a0019a0871204ca3f8770b2e66fd0006601f43f349446a32d30430785c23b8410229ead30006682211bb376c00fc8710d50ebe5b3814358b1ed30006662459a04366ed851b28c,
0xdcca6a89abaa7b31d93990fbb2c0009baa8d26aa882778ee8b80a816a6aa006cc0000589b13a5f0cddd980a13ea1d9c041d9600199b5f21c4357cdfa086d8481ec5d8e1db64ac6022a7d4e851d940006f0e81d30f364800,
0x6c368c07e2a5bd8a4985a2c516867bb2910589daa626b760025bac8202416ddda6d940cd9a6cb0ef74a3f83f082a349b33767020b2109f695698002b5aa1b2c1f83550e0297c47a02c1463fa9e0b3b2c0028dd971fc2ca9e,
0x1be3dcdbcd194643808c3e5ba3936500066990a3f80e51a0fc1aa8764c02826c7ac84002dd83366990a3f80d01cbe54692121c4981ab76b760003bb99138e6ce9cd121c87db0642000ccdaf90e5f3346fd0df1bc10e2128d,
0xde8909fd4ab33281a26124d3d2100004c0089424205e69c1582d8fd25dde85209effed3129a64cc299d88a69626c54321a96ec899158879082183351accc07a41d9449a688df1bcb7a215a347f68a7bda104c002674a4,
0x2063e563811029c86652875566d4d81f88936980047fb4c0340b2421b88906d339a3d331129a43f590d5a00a4840024aaf924249a515d20736980071b20b74a4f1a6073259bc816080109479d044ab752103836d25d64242,
0x51a03ee9049b76deaeb1051fa484feb716f2c1008c8206e10994b240d390800641944120fd329e42cb63c869084c92e900034c125bd5d62430f9b89a5b760038d90593cde4d30496f575b89a7b1fa485b8834998695bc44b,
0xa8f72d2a3a215e0024b5bb34c125bd12199835c6e5a62522bc57800c83748225bb0019081a044660deb20dd634b730909263fa69addc4bb97331bceb81f21035ca87d7405241037648135caebbd79af5fb3c57ee2bc57800,
0xa749083b0778f31fc1d8168ee908002b574a0593a00aa191e9de04537260e681054a92dd9bb087644a44c89b660d1e9497979c908002733311eeab6ae0ec1deabeafab1ac358eb24842bc1983da3d28841a2477a7ea4f5cc,
0x51a0d8d9b345ae0449d5a2cfb685924f7072905998af0002bcd382b05b25ddeca22427e87d2f99553457f5380289082184851acb59481a37334082cb72534c998033a6665199b78a6880c97ec77281a4578006697e999d39,
0x8fef39424950700d8e83294821a51633574024e4f00001a0593da8f070f3800330668ccc43a420011f8291fb15e1ec3e128524a45a48af0002bc8990122b288169a68f73303b8d71b92da218f388568c7ecaa9a21263f80e,
0xcfbb12dd8006db108d5dba00074239a250d2b51931aab4c0038dd288eee1c08dba0994a00033066925c3e929110b20e871b4f6114d990546f7f653377a9002887549a94ec1d69fb0eebfa3f9f8274aaea3800485732e5b0d,
0x6f33280049ea8f732e5b0d8fef3a651a6072c9826ba13f7330909135f3278004ca2264048ac8d6dc1181d47764804723cca000be6d3cc01fa498fe80aa504a4075a606d6ec1b9ab6653284a811a3520a650008eee1c08840
]
private def c210_8 : List Nat := [
0x3f54705780094e9ec7e9263fa4a5c384c6652084ad1aa8e00294113203235b6929c8e3f5a04a747e0d91633574024e9400092af3a65129c8ed01922ad2615028654176f50ea2947a88e804ba2c7925de94000e369e88284c,
0x73e24e8d3ce0284be3fb3508e112a3d1a00125542101070db68d00039a90a4f00015e6a41502f4e71ec946aea3c66357883449ac358eb293c11ce6c77b98046e5b0da8e1241b5286521a59203a4f44a599095a34e7e3cb0c,
0x44946a8e5ccb96c35d084d3f4ab1cf80a12a24e9404707aa3db681120b51dc2836098ce0578008fec99e703ab4ecc88092991d4a0001cd660cd24b87d252220e83b04f6b22a51b3a937f6a451c00127ae65cb61ae8426aac,
0x64d65acbd98a50100d74a68903fea38003a01f599095124e81165280011f94685209e7ed5a2b009a7eaf32ab944c06f39a6bd1332f48d7bd4b5c79ada02925480915887468000af09e7e63f1a90540bd39c7b251478cc083,
0x3f765d5a5983f512180ccc1cc7fe2341322b7480007d2527438d90594d340d95bb0011f82904f3f61dd5a04d3f4c9a51039b4c0028d1a908e11a4f5fd34b62ee6038b1972ec6b0da8e7e58310524a499b8547000ac034aab,
0x4c000578100254681782d8fc13dff8af0009ce3da8f250030cc547054a368d034b4d4680051e106892a383c077698d4dfdb76cc1991a5b177301c095b1972ec6b0dba413d59b9f0d351c002b00d2c9955b9f7296581c852,
0xa3c1c19f020f955821241cc068d00079ca10cf80015ea3c05816de9259421082260d9c130134c03b8c0af0000dc1c64134dc609480d665bd24b25121c405b80af00067c0312ab9a09b568af004012bfef0b00882c2582,
0x6c2131e7113202a0e46c9c01f6980019f4f71fc948770da31c39a175668167100f97abd8eb1058627580003707067d3dc7f25285d993674a351c0047e0a413d0b0778fe2be8d00b02c044cfc9606c44c8091551abb4070af,
0x8fe0795806964caac206db5076ec001d00facc928b676c8dc081da600151d479d606c7403eb40c656999484f0a18cf1ae36c6e1909833548ed85c01133ac001652aa1cc190eead4656028262830c80003485b0da83a9447f,
0x1a5075286c21308990122aa0d76b0201f698002cd1b66986a1d601603147addb500dc1c5efb4d7363f81eb7613ef5ab3bd816d075ed7437b9092ff3ac002ddab001a1a541b260816ec000c70e685c2fcfa6ce946e6800,
0x106890d28af35275a9ad36a6ec363fd470160300828f06f69ae6d1a09eacdd0a0e424c0457800b77468d3052998e850951a00049091b67b9a00239d280d36980054733ef39478360236999484f742136942ac09802941d47,
0x21ca3d636fc06e3d46f4354a4cea8250213fb100033966d51f210006687598fb3940a949b05d20007414680e3ad51d9b33548ed84899019452d8d35a60009044949602c4c947b3b06f51c00333668904994963ac0028f242,
0x22b2da1980f1f333b620006601f4948874f602df284d424aadd54b625e4064b5d2000ce68f241069755b8da60002bc151a48fc14827a160ec1de3fda606b748d2836c848936200b03cf955821241cc04578005092a80b00d,
0x34c4a40792121c49a25b325693307ca5109b33555814d880024bb33b4c0a8239cd660a3c9480b4f662c24da60011f82904f42c1ded33bd34c126e903451bb125537b7ca0780824109a9f1875a600048487126998d7c6a901,
0x776eeb0d0b2c36ed366800602b688d1b186bb30006c4560c05076c4000a37626cb07012594ca241c44db0ecb0019053da84954698948152424389344b9993607c90199ad8528a0e664ca41becb000a3c24037c829ed424aa,
0xc055820ed9600365844c829eccfa849546989492121c49a25ccc5e93607c8d5a6a4061a536c414df0fe1dc39b100accd4a2cc81becca91526a554bd9a13556b24a8143efdba0a1894914c35a1e001d7ba2a98266a6c76,
0xb144047cd896c2b216391a1f00461aadd1e9b380033966c89520dd56c246907329091906551a624249a664bb9b112c6a8dcb143e61ad891e8b1d6e811d9a0028f083a1f43c0000b018f95094a234db2c0f010976a9902ecc,
0x6037f4841aeabd578003290d216c36a0e6c2c048091591ad789480f098d014193066a8b049ba0d9a0023f05209e8583b077d9943cd2588069b35126ce24244e5536107083994d0f001288d30499992a86a90e24d0c57a44b,
0x12b530003149eb91ec1930648816fdcbca19b400067dbfac90d89ae1e512167d8db19b3c003296c283b6700099836cd36cd088a113df2125391da03242616582055ea9003ea4ca4a94416fdb6c2904fa863c75e897f66800,
0xd9c00159b0141db34006cd24244c8c2125f53517f3cee4202b670444f64a767d48a9352aa5ed034cb369ad8ca6d6369bc4674388029076c3f8770e54c2904fa8614578b868a161b769534003bc775534a20a816b531e63af,
0x6484bc49dfb2904f9e4bc72e3b48006ce65216f68800a9a13f683a1d9c13509044558e7e6627b014254d3129680ccb1904cc672931a905c6cdb31bd4d0014dd02d369794d7680007421355639f01425449b3866a13097a83,
0x9464a40784c9bdb48006d1088a10cfa7be422b089a127434dd02d36a6ab365e8d41d50d133000159529075496055205600056603f6953740b4da9aacd97abd4d31b11d43d882e476d8c92fd9484cc2b0560007421355639f,
0x56482d5a82f56e24ed316c5092ed112b2000749d2869b4c004018050005b0b60010fb69c493623821b668ccf57cac1597ba564001af82edac936d3001b3a9ba050b74d959d3559a36cd30d40c90d7908ea86844c80ae8,
0x7434dd02d36a6ab365e8d41d50d0578002b352907549605520ac80056767c07da02b34dc2fd369054d4262cd9bc698ac8007421355639f12a24d2212f664e90264de34cb3666d8ca19634ac901412da8c99552b4575ee159,
0x974d482a93d331981a62529d92e8008fd2882907734db30ac849954439b8cd82029740047f3a0758ac800cd22bed31a5b1743cd482a08f4794788344802ea6a1624848d33050da56782228433e9ef90929ab256489a12,
0x5fc02a8880001607b65d0f0011fa5128d0a41d83b9a6d993306b8dc4cc125424aa21c4987e9fd45536225d352034d9bc53741cca41bc82022051822ab01e135643a24604ee81a660011fce8642a8e0399acb648e405bc266,
0x975331a90553336851e34c20d86ecea2211d47b290161a5073801fa8b29430c0fa905a02fa2609740027b5084a498340a500019aa2c126e81160008fe7403ed0f33ef381c28f652d0034a0e2754a1c03a00983f522283,
0x3520ab6851e106c37670527cabe97f3ce0151fd532b408f63194d8d0d31222332445889ecb13074165c4bd99b3566e0f41f1a433868bed4ba001bc37b41c0e194d47000998d482a93ccc16692934c62e888006f0dc484266,
0x51fb458627b0165340047e51a9983b91320245520959944ce5861a69992da2194d01e3e4934ce29a000fd9241ff1f81551e107b4767047a6e8142da42a6cacc1c535e3467d3daf601efb40025d24248089918425446c5d47,
0x55715ea504d4a2ebd9d8973ac0024bb332b20a92133008811c94a8f4f602cac8008fc1483b959068112e964134c564002426691fc1a8903acc7d9c85b12eeb4ac8007da9746c0d934b25d9994d0554792133010611c3e929,
0x1b9ae29a8f9a6d4dceb034a3c9ef62129d720575d4cd9049441ba692613875debcd7af15fb9732e6002a7c76a193ddde09c7462652ebcb7949a5348002e22a1e2a5d0011ff2101601aa3f65b04df80dea459f0143caa4da0,
0xa9753286145261441d617b12ef20ac80099836cd3528c8ec9156d96081578054a4a907f2a4aa6a95432fd9fc0011fccf80b01807a8d5bb59a698eb0008fd904290760ee69b66284954484871261fa7f6664d845512d130d7
]
private def c210_9 : List Nat := [
0xa6bc68eb00033e9ee3fb0d82d4dd0280fa6cbda9a97b0009099804408e4a547a7b0165cc0015934b62c1b1733520ab6851e106c34eb04751e02d4219f4f7c84949fc242461094d45fce85ca80a0a41dac1ecf54d522a4d4a,
0x79db787d116e3c190002426612782392951e62c058494f65340014db3c564fd9242463f07fc7e3520aa8f0832e66941b1d650867d3d97b08ea3f908ac230849d0d3740b4db6f5351580000580c608849d0d3740a16e9b2b0,
0x664132521a659b33a66d8c1df636249b1bfb67ed0455d1da361041d2be5cc006d0742135092ac73f3336680a12a24cd3548a93529d807d6641182636c948414ac800d9d4dd0285bda14d9599242463fe9af1a59a36cd3064,
0x34b62c3259e06c564921231fe5cc0580c608849d0d3740a16e9b2b3a6bc68320004f6a10cf97b25211d47e92e43a4748173230849d0d3740b4db6f5352e6000b9d3740a16e9b2b3a6a03d7a973000e8426aac73e0284aa44,
0x39a9d8b98008fca342904f42c1dc560336691fc9b0af0720e9a4ca267026d090a17625cc0028764c02826869568eb09d0af001479983bd3400e45600015fab6abeaeab1abf586b1d642b027850d267e63f1a90554784194d,
0xb6dd9d80450ee9ee3fd0f2f600186ce68fe13687b26a381002931f2f60023f05209e8583b8af6734781983563e814bd839944d28902546ee2bc003266e6834bd80077a0f41cb348fe25c578af0005cc153300fa4a4e803d,
0x64c02909039081292469052f6000fe17b42cec03486d558c9805039081292469052f60008c2123f80e5ba20561ae842931f7ca1153d9fc0013990285b0bedd1d83af0741002927a6951e89d9fc001330d327691a414bda05,
0xe30c994390509a0295a4ce0223e563a6900048489918424bf97d00a02cad0bd8004f60e147b290d2c981c83a6809e9991392e6000b98af3520aa8f3301068903e9292f7c38220af000cd04ba522f613dd80690b61b5563a1,
0xa4859f297b7ee0003687361aca42f837656fdc0047f03c038b99730011ce4e20e7da0023f28d0a413d0b0760efb313483d07928994921226461090695fcbe9920140751e5348003a11fc3e80e2e6690bdca234c0e6664b6,
0x240461093a1a6e8142dd365674d40f2cd79cb28730ea892fb4003ed03c0393dc8d07041547b40c658cf1ae36c6ee01c2a47098ce13d1397da001fb9a6072b369ad36a6ec34b9b268e61a4b98007ef1fcb9c737da16d093a1,
0x42e849d0b149ea8583b5839f44e50b800700e0c851152464662444635485c001d00fa5cc27a1734c0e566d35a6d4dd86ba164c134b98007db1fc3687361a85e9ba050bfb429b32ba6a0e966a881a802b6e2f61fe85c003ed,
0x6573ce9a84c126b346a6dc1ffb79f687d112ea67d84e2e6001fbd3740a16f68536a6ab346a6dce0c3f00538055891c26bae7ee001d084d558e7c0509312ad519c6320998ce5263520b8d9b66377ee001948690b68399203a,
0xdb83f07ff063ac03d3d9d6000c35d084d558e7c050954d2c91930477da0001d0406652909490591a9a40047e0a48583becc9452a890a170009a4d482aa3c20cb983d078a3c05a1709efdc90118424e869ba050b617f68536,
0x20bc6b6f27b01cfb4001d60a48583b0777da0f38728f25202da03f70a21359203a6652089c9d6000cb4263328f24e5fb8008ff43d3d80ebfac076590822d1217a1ae022c9b3ebed000fb69ba050b7b429b2b32494d5668d4,
0xa6ec363fb2609a139f2ba142d330bd9d60011f94385242c1d83b80ad992aa3fb264f76a02686901cad1590118e60010b9a93ac48490113230849f685242c1d9f2afe5f40280a4db3ac001d0d3740a16f6853656648e9aefb,
0x9b5295639f01424c4abb04d21f59303c51ed031b632c6b8ccac8003ac0a8d25880671f90b85242c1dcd3039d992a9932872424389304d0153326c44b5e8ad2c50f9023625639d6001478419d634c0f41cc73352b369ad36,
0x34c0f41cccc24885d86ba164c134320002424808c2127da9a40015924885d86ba109aab1cf80a12a9a59303ce1ca3c94cde664130ac800a6e8142dd365674d5668d4db83ff8371a01e9ed0b800d9bb40acd4861ae871bd49,
0x2303c662959000ffa3f12a09eef55a81115e2083dbb26601f894a7a082d44d008d086ccd9a03b274c923f84d0b3184ac800692cf43f0af0009ce3d80225155b351988bc192c70af34a5cc1b1d609f1f8d482aa3c20d34959,
0x3f72297304101ca1d646f09320686f8d420b338b98002b24b801004afe9b3785802543506aa20b082be4bb30b0420a424ff202a3027ab502408408ac84e89b9639d307810c209ac53cc91393376a2804e893346ce0a26920,
0x8f4edcbc9790001f84db9942e000b98434e8058eb1242467edb01085c6039646f093274d00a9e2e600251121226be8eb0004e45cc90920226758919fb5cc039646f093274d00a9e2e6001332fa0660593a1d600128892123,
0x692fb41983b668c904d84d9eafb4003334d240520aed764c227753226026826d335514d031b9a7da001afb612109a4004a23ac48489918a700597f266a7350005033a74cd2fd47fa18165de2176922084e97074d50428d42,
0x64c1650ba9e6924a44eb9b2e6000bc9233f668089a69066cd2e6841076c9026bed104ec8b809b2f2001a4cf5136fb4004a3082a1cd000a7da20911bb26105c2774cd13692c26b348f40ccdbb334d24c080ad08823a0d0000,
0x761a594973000564d2173004012bfef0b0035110584b045e4d00434e8085632b53a4564002724d20cd3a01e042b21630de3400008990196c5e4003fe8fc4a82904f77aad5ff8112e64a0bc84307e0d59a2870151e82884d,
0x76d81b390d89a002269a42f2680d00004d921095101692cc1348829fecdc2904f0ee22044b347460f02db2989a001ff47e25414827bff42c1da511d624244c8c2125fd2a80a479082dcc842059ccc784107b08ac21bc4e5,
0x9fe148279730ec1dcde9a00011f15b0450169ecb980007a1254b159000190179a70560b4ac97325c0080257fde16006a220b09608d004307e9d010c4d348b18e90de590079580690dac98320004d92113c12a660cd121237,
0x26c7f00026c4ec0089402d34dc628f23b3311786c0834425659d1d04842226ca524ea028d01a952d1cdd804f42c7f2661a00001a436b268e6002311bd8f85cc2284f4f6ec00585658cc98ec04d742a58000520aeec0de800,
0x12e94a7fb6709f21c1c83b6a2c919709509a1a4363af93800199a6f26521c0018b50062812c760007f0011287fc9fd9bb393a069841a4707a5e67fa696f07ed4b000affbd6c00d4441610bcb37b049a642833210ce938487,
0x2ba0023e32e04a090055a1590b1d3e8e51c60e562b33d049f2d109021c43484132b46eb62acaba94460d7d495fc64e62d483f6554aea295b34886a95d0015ff7aa70b0035110584584ceac10d844521486c7605a6619c883,
0x742a80eec9e0013fc2904f42cf9651212938002311bd2e6aa027cff352b28ea1dc58ca58002494fc880d22b7340000d002a348a581a035938008943fe4fece99cc5e34c20d120974a4b08bccff0a413caea160ef2498fa05,
0x986e40c4fa5964e473350599506a050f0012f08710d409c78899185f4bf80c00a9b73140005209e165863aa4f6135f2c9e0007419d03612e9ec058254f20dd3d01852d270d4aca93c14827a167cbb40eeaa152c001d805b,
0x82f9bae7e6dba1745f03d93746e80047c9b61309ccfaa1e0007b50f0480293d499598130808e69f6b289b88902cac5a04bdc1c7831965640983e1b633cab84356e35d5d8db57e38d618e758c07d6497130bc580e0023e4db,
0x4f6c32038008c46e82227b0160953c8479fe148279733740019b89712691e4f4ff7526a42384d09d5093c32e74202f2bdcb0ba9eee65ce98a49091c07590885a0632c678d71b637e3c48489918a1e090051619acb3337905
]
private def c210_10 : List Nat := [
0x1ec0624f12121c7f651435249314004aa95848e4f0003a00d63e02552d28a5512180e000fddcd52c0014b1ba80e11d3c00b4f60d99b89393c13dd484d09c1a4364726561323d4fb26e6e80030c652ea434c9e0013fe4e04f,
0x4f4cd09a08813a6f59c4fe8f8114320001520983212d006018ae82b34a68001128e306619cc5e1b436cd30d41066e8151a49fe14827c0793885a511219540d9861d004c0019703806f01c19cc50160955b407000b223ea84,
0x7c9e808a7958a6acaea7ba546d86e6435a4050dd0007ca04026a8b56016d8fb1c080574004789ce1342daac752ec159933152002310640a413d5a80b0229ed3d04b07ccbd210480c80023c05109aab1d480a11accc1f1ea,
0x234459ba49c00133e6017980e002bfab8b01612c148437410cf528b68a04046ac868e37820ac54f404586000484cd01f2376c0d9c8610d99e6e80026d0c82a42904f0ee6e8f5345122235d504d7ca9ec2584865a19000242,
0x9544868780098a10cf528b68a04046b470829e808ab54f013c28048901314002426680f84409d4f40455aa7858a13c285ebbde6ae3c501bd8134db5ed756ab1645ee2680500833807f01e4e3005fe5e4fd2f7b9b31400108,
0x2621900027f00c4a857bbd10488c3db3092e1f89486434ec32628a90a413c3b0772ba10cf5345122235a3baa08213434b2b0c80012103e4f40453c2c52bab206f1b61eb43d0b4a2954480908fe876574004b799e6e8fdca2,
0x7a42e05c0009993048c014559310f04c40006e9af35c219314004d260048ee69ff826574004b799ec18828a9000190970020095fd36a6cb0069c0312a57e2bd1058466160a421ba0867a9a288d46ad1e433610828d93d338,
0xd5c460fd6af892e87586bed63aff596c07ebb0761ec21700017630560c414be8000180293dad40963b27edfd2775219c5492ec0016edef3a54aaf700c8f82a662eadd5dabf586b1d64fd85c18017cefc5c000a285f4bb3bf,
0x5a990cf104f558efc002dda5533cd58102024166044ebfa05076ad43000015ac6209e142f5df737aec2f65f8a9415af6df91708906c0da58b7bcd59d2bdc5da3e04b4f73f80809dbfa3c07617d2ba5e662124b9a3ff56b04,
0xbfa4d2a4338a93310002dda546ac06010bfa1b42904f52cf9765a120da001d80690b61b5563a96380509a2d067079c2031f0da002471801b4b17533bf0145f753ea8d53aab55eac75b528349e57517f49a548671525e9000,
0x1382b9bd558ea55993337a002474cf9948d5df8004761ed1012867aafd1112a1b4b345c0004ec9b495128668cc24ba4211021c3e87e07c9e808a78170f48368da77e02a6205209ea595a4cc4241b4003b0a941a4f2ba9,
0xc2b8cf0b635c798db1be38c738ea0163ba3e6fa963f34ca6f8002c735ef48bca69d5a7e4fc6ae6d5abc82eb06e5ac6b26b2acafd5fb2607a400269124877ab4fc9f81ffab9b56af46a7ff583728adac472eb27f0fd9303d2,
0x40a2256a34a10288dadac726039cd7c8c46a9a660b721feec0002ac75202897a8337c002315f7bf17e4de85209ecbcde80037b1f190b2f0158171f6145a8ab30363d3b6747039be112d2a7e88137a001d81e07a488daa632,
0x14a0c9812f6b62251c1be0a413e3e4f27501a43680037cec02747c37c002474a64708e0002c8370efcdebb00a413c3ba1665b34826a1275523446a3520ad29b94a426a43956afa02c6f4001be09a13834a0d8f4c79d800a,
0x942bccc06d0000440a27855d18023810080a2c3200004c6a01482c05c190d482f37a1b4010044da0980000300c9d8de8001701f43f2212529d93686d25558c941ea08eccd3c0870160453da7a096110dea241b4b1c772d4,
0x4f49edbd0110183f4be98000041483cd20da00267905400406308514261343206d4f40453c2dda54600d580c35235454ca286e3f03200007c0e81d9988c02bc055190da001213336f3254368110281914c84f0c80013d3bf,
0xa3c1b4c003e3d49e99a01111021d1b97694c5f425a7b0217f4762d4028be0809119a4d9c7e064000030052d4470134271e28c25d90054a9a4e91009760006f827a9940280269238000ab9ce86137c00199a356c4de42504b,
0xfc8843202e34d47a52c5e448415001012220f41cb343a08dcbb00b4f6b2022db36ee028872885f2058320004f2b169500c94c5f422db93f2a6c2884d6265d8002426c41253db7a0160307e97d22200131a762541906e224,
0x470c300581160e9e94f83a0c01d98d980000b153c1ab0760f203a7a6680504389d532e9c27b0c0009099984311aa2da381008318d3d0480229e11c000afec315fd801ab612c128cb480493c44d0786000026d91c4a11d87d,
0xb81802d84b53f1f02c3aa0009e0240474f62bc0800c11aa2da384060e14827ab6568c6902a16424dd5860008f0c8c28b07000b1d3d1b44700003202f34e0b5ff4cf4c64a8578824461ed984970fd2dcbca008c214426980,
0x9d1863c3aa3521318d3210c281506aaa02cd71004d29a6279df80091a585ae0fe6b8001d8058754029570619cec68263b0000ea8d484c634c863d205424dda4686d75400230c620a21cc9fa9f740181d800015ec818c998,
0x3c4b21df9b86180002904f7a402a011a9098c6990b2d0c285826a1253534a46a007a400057998096c8596a1642528a010007a46a42631a6431e83086042c8494fcd291a801e900015e66025b218f4859094a27a4001d804d,
0x7ccd13d08810ee91ce8610c016d553a78c40504e85837cd2a3e04d2773e8df000331479a4db539a8919a1d0590220439b37497f6a5548a92ea80024266621d8600b0229ed3d048088f49d804d09d1e1d51a90980296a321,
0x52d1ea3e4a2424ea8001be024040062780780ed9a08810ee91ce8610b6e9e3109d2781602b349b6b20d5b2a8162b52fedebb1e3b0eb8ed3c17b2c82dd8df7b6f79ab0817b8e804b98a5750344788c3fcae8004f6ea8f504b,
0x78cd14b4d27a41dd8fa066b81b51bb776b800246b5c230d7000462e108018fc8d40c461ae3d20002bccc1ea07ca5a511185fcbf090bbf000ea8d4bb008a12ccc1d039aea80047a8f884a46ca40daec0000af3307a82583e,
0x68e04420a7a61800136b0cb1c5742904f6b8048063e54f0ea95b0514240ec3b21691b2898c1a9401348ae8004f6ea8053bf352d702284b3a0660e6b5c000d701da7865ecb40887642c1450929f9a52350035c0009e808a78,
0x5ba1214293167022516baa7461df843bf0001843050375400116bb342d2aa5124f45a0015a2b642c84a5135c0011e028b0c6b89e808a78078cd04389d74ec300003e074d1cb808d086e9d9a09d6b80012133364612046a78,
0x9512a890c02000aa1d358f02c184289d3b209d18f461a18165de31c2f5889dd6233d18921b6253f67f5bfc020009e808a786b80f00e2969444624d2fc07e48545afe020f480024266610c4388d516d1c080415909e808a78,
0x2ba00110128de0efc0033092e1f43f15d05e69c57bbd446c302904f77f639e903e0740ed43b472e09e31088d08604808b34938b216389d35901d968458040689ab9e74a1802dab22ba00028ba642c84a514070010090b4a2,
0xde64bc4987d50ecdc2044d000028062ae6180017c2f540ca89ceb9f25e6f800276254cc24b87d0fc574d418005e9b4cc14d39a6f99a1d001822043ba473a16c30c6274e1609e47c162101441800002bd86198300000c015d,
0x64f4064a840988481099fa6cd1340048d948706620006aca2c9c495001581552ae06c051ab27a1260ea77c8c0013a991c6a06c0e1ab278e4224c9827a9deeac210996b318c0048e94a70480a13948be0df535a6d4ddceb9f,
0x9940013d83898b4d69b53773ae842884d27ee7e62800e312fc6daaae429e8263b00b01e14fcc500123a52905202802532f89a14663084c08e0e026a134f49ecdf0140217f2fe9be0013e42884d61913631c8c0169e01e038
]
private def c210_11 : List Nat := [
0xa6b4da9bb9d7435382688773ecc84a9be001c625f8db5bb7be6530d8c4ad858debbd97b6f742d230ba57da0061a00246b040db0b40030d0c1b4102b182497347e2e71ff0b50030d000e755030da9ca989930d0001603c318,
0x37c000c002b05869549198a3d17841a2489a6a4df00c4f60d81c27861b185d08580c2aab90a7a0993ee79337132225d3b402606000007d140d01d39309e4002474a54013140005109ac318680037d31405a7806e11c1c30d,
0x98884a8a00059035e88a009336a091cd4a22002693633f74440046253e1da8800055285a541d6a1e002474a598a70480c618c52997c05109a84c3b4a23f717e2683b084c4a790004f4c639083889a0013b12a692574cc1a8,
0x8c2e8a7ab284f416444899084e81a8a870d227d54130a18ef0c09837a22a9ebbd328e2a80050f02a0593d510084165a8a8744a1f5a0130a234d6865367794dcc0983746ed85009f28ef45eb8aaa2200288ef8a220023d47c,
0x666cd24e045b1c276010aa0012dce0cd01ee3e163ac80220413c2c551610c1fa4250e6ac0a4c02038fe541fb306001368aa0fc20d988aa0006f8161a58bc6628f2249e4d7005a7b06c0e1ab09312e91e8a5110c3c1428811,
0x1b6740b987642d331092b49b6044df00091d316529058c24065304d5f01313d015028a64c180015469c15bfe254cc057bbd92e5743e87e4466a0c1b5c0240456427a58e7c8208eb3e143da397050ea7c0b62111a10c2cc83,
0x1b7349d80004f536c262127613306dbb000118428a1299836dd804c4f4c60088384f0f4c0071897e36dd804c4f4f45e9815568ad90921691b349003d1000aa150a16da0f4c004620ec85a26ed0542f4400276476574e687d,
0x50e0d81c28b6ac9e04b93774618687f214f41081d3599d64c1d80008c214426a9a306000551a905e9b4c18aa0006a0162762ba4a8df0008bc660c19be34af45d847c56c13008a7a3060003b2167a6ec008ab442523666200,
0x4f660c2ccc57606a4e69a5b160e13c3d1b18046c6a7a098cb597a1242d234ab20039a0038c2cc1ccb280b7214f413196b2f09a85951ed07a20013b23b2bb25ce687d1b6b20e85b408a0453d04665acbd09216998734000af,
0x4f4b1c209f02e0a1da38430344d446b3473ce944e85b80eac9d800096e705d80110389e16328707ea2d9b810110b20c1b3436c8041e64136c0013d2c70823ac7b97089c10c80e3f9507edd80004db178cc51e01403041a24,
0x92f39c320ac07a0e4308601b25db8c012022a7cae8004c66002904f37c2a8e682f34e0adff12a15eef59815d92e2091187e36cec00881c4f0b194383f082a2d9bbd20204dc44242666b20c18480b2a1516ba3262ea855000,
0xa6b4da9bba10cc13586b9d73ebe25308e1264bc26460670100888002228ee4b86407a0e43e8d93a1c60bb012022b21639f23e0a7c320002ba6978c535a6d4ddd08510cc13586b9d73ebe25313f25e0423728d08057400111,
0x20ecd38d0494f62b0000ac2ec02c0aaaa158003409760b05cd5a205424bd6459c12ec0023129b40a8497ac8b3825d8000ac3a0c8c248ac001055638e458a02d3daaa092058e828108a5740048e98b294809052ba190d2f18,
0x37c0023e2a808a1313d93c5112040a1be00139c309b60926013d8540cc032310ac0b6041588ac000cd121252072d1d222946fc818db00007a12591980000114203272ec0038c15d158150334620b6815d72b192522c44106,
0x2222b0d2f18a6b4da9bba10a219826b9d73e4fc4a80b4f20dd9907d10ece8c00471580011dc970fa2b0a683d072cd0e80871106f82a0668c4e85d705b158001ceba40c21802dba78c41602b1be014031442c84f6aa80b5b4,
0x2f26f80022d8c45cc2c80c39a9ec24a2d0001dd0b4a82f27341e8496e2dec8722d0009098f83908ac713d84d7ca7340028d66e740440890929ec0580c020f955b073424859d1af4950818df00091d316529c12f219088800,
0x242f446bc469a8380dcc4c79c00163c3d82ef44004a8952279d800091d314e0a2d06c9ec063e594c144268406269080028d0209ec248383a09e43e81172b44028a2d0008ee4b87d2226f91686136c0f424b2242c81654371,
0x4012666c1192425851680073ce89d18920a2948483329f010943b3e4884bdbf2a940084d0b4d87a4001e72169508012a4999b04648a9202425ede8cad1af11a6a0e0373131e70005511f1e73b04009524c9232324566c120,
0x7caa6d3d811093c614c1a592e444db1110006f8d2d8be316329ad8da6d4dd2122d06c9ec0580c7ca9e55b0514240dc3b2169b0c625420037c00146a2d0201653d8490707413c87d022f484fbce66402943839084c850b4a8,
0x53e145168004f602df2a790a20dd8c14d0008ee4b94d0c81f41e8393a0ce8e6a520c28b6311730a8028062a95109ed64016b681900020542cd81ba4cc1f48b4000770b3188df00091d316529052021903200037c1520a866,
0x158148279113526f8321a5e314d69b53745a15262a424f61241b0383a08943ea8866413197a169993488c1212f6800b0c830c80004f89273ca200000b018f955b21242d331210008c41d8a684906c0e0e82790fa02c08b95,
0x2a9039ee1c345a0020f98e7c10b9f38c62220002886609ac35098aca6e81a9b5355ebc1882b5d170001ceb9f12a4fd9900b06ea3c560004761ec942914e6cf4d412a1709fcd48aa000efc5502d05c69948c5e33147841a24,
0x158002528b88f0e84d35370c218103536a6b2ed669212263546ba2d016a3c1c0376dec610022d00129d7ccd10920d81c00d51a7414780f44ab3ad9ef81e44150ca548f8db6ae4320b67e47dbae9f0bf849897260444af95c,
0xa02c1e654950785da3e20542528b835cd45a002402aa06c0e1ab28f68024d239309df3a81d3324a2e0db21fa45a002528b845a818d4cbc59a6986a4e20b09dd0005bc8cac47e0ff01efa9834db02a2e0003a10a2198268ac,
0x4330c622ef7df03c8e4483390002544a9248f48002aae433353b920231be254cad40d6a0899054330c61ec7c1fe3402db204ee000861232332ee5412024bb79e700099b358905a89529dc004780cc13586a2d016a3c1c037,
0x1aa35ce400b018a3c1c037994c619905412a944c0323072c9da884d44af956edebbdf7b2f6dee4ef6a10037045a00254293b9ac107fa770012001b038092a36b600f01cb387cbce7a481ad44bb24046109913dbcbcd3b905,
0x3c11340044d8fa0d9fe97e5ed6387fb356c691cbf00040a16d7b3a420e3fd23c31870386268000a819a71402000cc931318400f5c004d27d24907e0ff952035654531cd65966293015c19822057fa02e3ebd30008b4d32cd,
0x352b346d9a61a900a2697e40d2f0921238c0b28730ea8930d47d70615800006af620e3fd0cb5edb80dc2658e51ed023e1300b6e9e75ba4133180004d27a649023a8f68002d5500d26134cbf17e00002807b0d618b52feab1,
0x31a31210bdd48f084004bf1705f9169a959a36de9cd208e48d0b1fb62b1f10084c6bcf4c004a8248858fdab66cc02e3e836092d8dab24745a00152aa60cc0355097e0001dc2cb1762a0e05c0001594dc30860a6d4d45c22d,
0x35e310cd9968303100012342d1f18a84c402d799f0009508b49212342c7ec28c7c56d9a5ca854402aa1af037084a1df912f260cf916800a18ef210e61cce554aa662cd0fca1ac3128e2d4700e17f4fc80055f2b06fdee42b,
0xd73aeb5debcd7afc8df93e28af1462000564c0d073f2001522a4d4aa97530df8008639a0e8e67188944cb12f260d41d05a512f521d7d49a943100050c9d8ef1db89927a2dc5abcb32c001f955f25e4c0df9c06a10ae179ae,
0xb39675dcbb876e2f2158005501d9f900e9520f424c6c8420026dc7a0ec7c02647d550cc81b00d4a27426a9b883000334be908ea3c0581167d348ab2251ac36e614cc06c4808c47d8901d909482744e566d85407b1b0626b8
]
private def c210_12 : List Nat := [
0x67e514000b8189ab6ab9fbd5d56269156d5e8946b0dba81ac1214ccd624808c1fa1fdaca242b472b352b78110a90621080d95211c24c2b6f8daeb86b8ae3ae75d6bbd79af5e2bf628a9a2008c400165aa0d97a85666cd59b,
0xa2f955a3950221502c9453f6cf9f48471880026915644a36cf95409993508c0fe7d33082383628a0f5422428f81d9f954837f524a413ea94ed52ebb428a00026040664df04ab5067e935210008f4d00260406653744a89c,
0xa6ec49ca84d28a0038bcaa28a002528c4014030079453525589212342c7edb304765ec54262016bc31000156606420ab000950a354392442c7ec1b0408fad99978610a20f1cab210a8514003d3a6b6329b58da6e8b4d48c4,
0x28a0017a17e40c908001569553441b5b351a3ec072fea806fe9ad36a6ee55d10594a8cdd840976a2e82a0d4245a0025fef817120d9684937e002d40fda6adb69b200a6ee54ab0006bb17d001c19a0516d4121a6b28a9b039,
0x7caad253c040228683b48245a0025fda81712a9213e54268b00028f0165140500f50ea341b04094e484934a270e0e47ee4528a000a2a2d0a2134fd0b894469921535b194dac6d379b0800e09019c2c4a535a72601001ca2c,
0x728180a280094cbe006a2ca6b4da9bb9509ae504ab3206e1098922c0012fd7b0b840c5f91600028a0e01bb3212a8b0064a78088689090e0ed2898c1a6401360a28004594d6c6536b1b4dd1684d426e525120034d36116000,
0xd81c1569a36cc7da545fd1219b9d012625c24ba022336d941e02a872ce49e381e558004a780a5583b0379049a0004bf9782e10317e45a000a29fb6bb17d001c12024191600a01ea1d468390740da713320a21344ab18,
0xeccddce0a0138e8d818006bb17d003946242541d3324d0000e580b51ead81b876630801aeb6e6de3f492b0639600253c7d24c1da5304c904c6008a00608d747e9cb000f95caba2568165000116bb55eac15694e9a10d156,
0x484874cc88c36c732d4396000ab1fb6ba8008290120c8b0ab00045b4d6c6536b1b4dcab0510cc135098b8998698e5836070a3da000b4d0c0d0036d1fb346d98fb89039a2323f73c9519b89312ee80ab000728c544a893,
0x1a8b00022c67d29e68afe06c0e0788f21f63e8fc3159c33303b8db34cb52710e60a31398190140cdb626112458000909cb1fb3308091534cdb5b703767c001aec5f20272e53afa06c0e390b15cfa1d9343120b60ea3a22c,
0x94ed9d0d2186305140031567c43934537a6d4d566acc1a839a1a2680009a1ca84d4d000268af91e23cb90c4ccfa8193433e0008b02ca006bacfa53cd15fc0e0788f21f63e8fc36d99836d6a0e689c44a2658d40d63151aca,
0x16e2d5e59960014dd02ed0a6c3546bd35862bd0829202f64636f196000e542886609ac4981b9406c255223d79553917f03a352270052847468b4981962ac000a29a92ac0280600fbfa8b0fdb5d400414809064d00e01b847,
0x6ba0023eb3e23091106cd87403507b25286a948002fe6d7122a042b67c0026c4a434c9a0004bc2fc4200500f5fcc048c22c000c567087642c1dccb3952ac14426a1221cc4981b945e80d84a8936300e942130a18ef1db8a3,
0x30228c5abcb7d200049897740f5c003326bc945e98009b06986a0f6944d01b6435224932230e68909108cba06dc1342632d6ba002551a99a88b2c658d4a4144e9c316ba69a661202270d6230e04a4001a03f765a86026370,
0xb1b630bf22c01e6a546a52000d746a8d7862d74004d4458d7490213226461d12fa88cbfa2400da80029fb8dd3a274debc2b66efc92a04c9af20cdc35d0010c61a8e07ee001ebb376aca2024c837d3430984037e4001de3b7,
0xcdb642afd8f378552c73ec66ecd520bec00024c4cbe67d8639f60008fadac28a44744d459f8a04a4001aea52242498874d834c3525136c8626a42611f4d10d4078e1bfa47c0053740d4da9acbc1aa35e18b5d0009481b35d,
0x50e0295400de4294a9b86140d4da50d3506d6a37c4d636eb38d30d46ad0c449e6ecdb57cde1547cc634c742423e000bf58cb1afb23ea52434948000367e4135d13ec1a99a0e8e67abf9b73743d87c461f6000862fdf37434,
0x60266c002525fd1219f36ba80146cb03aa82cb6cb99fa8469accc837af332cd120b3707a0f99e336339f719b0004607da684a4001992514c504c909a69b06580066932d9cc2a0594019cb38e707a647c9212342ccbc26042,
0x3709880028d01e038bf01133e48109918956e897f04913f501ab3517af506a1252001362519a633e000cb58d21c436c64aa6e06a42622c65e1dccd80032c66c908fd9b0db0d31960012a8d484c65e1dccd80a01ebf88c116,
0x1a4344d14191a200241b2d092948004d89446991500066425528a2a242bd0cf81133e001312523528a800196a6e1869b47da6bb41151a932c0003b85962a9a0004bc9a8044cf92042644c8c3a25f511a2409f01a39ce84d5,
0x68191debb371a29525200a01ebf9809161a4001cf3a31203440028d01e038bf22a24084c8991872abe97f0544a4109b53f2ae1a26b8e88d0fa18688d787ba1341c1e83e63a1752618c318004d488d120dc8e6d09a0e0f41f,
0x1a431a9bd36a6b2f17a1a924084c8991851bbd17f00f01dc84dfaf624b3587cace34cd584989748e444ae15f8343180019f18c318001211fb361b61a61a4000631a90992f1978111a484c8c17b5fc948050c6001360d3402,
0x4004158ace10ec3490310e2ac318000d2a6fb429b1a9a6bbd17a00d2404636f0d2000e542884d424e51ebb03624bd04a8366640e942130a18ef1dba5d16ef2c6900018d6350310eb1866cbf22c06c03cd4a8d18c000cb036,
0x25155b3366a8bc66198e6510689332663158148278c428a3181c03766425528956400dc1e990e3f63485500023e184303182ac001ca39509a47c003707a648609cd834c3480028fade02c8fead3f7abb57eb0d63ac9340c6,
0x6cdc5ba4e60722b0002fa5fd2e40a49924af446d0db34c3507b2bf898584dcc7a188001bdcaa6fe0e5fdce609ea49f28ac0012dd4a9a74e6ce722254154000321291540bc1582d7fc4a857b300f6190000aa058696c5a92,
0x1fb0d069000c88a68050145f0318000ac18c126da038590dc408039603270560006f72a81c8106fec048b0c600191268caab682b00022a42644c90b95a6816299ba2a64efe5a0ac96e2a9120aa0004808c0ac18804146834,
0x28a697f28709ba634ba9bd2c13f4ac78d280b4d32c4b68514000aab1480082901b12e542884d426bd25102d34ca466644b1aa3707cac7022a3d628f415831869010018c058211a1fb0d455000534b20050141f0c124b44a,
0x9780d81c35d44c3546e28d1f534407c3d5fdbe2d9a198f91e82d9a6092b3a419d01e43e03ba541253d09995612e444aa15c2bef72071c3222001adb360733bcefe8974fa204e687223a1b41e842ac0014aa00202a7d7d015,
0x5adc5a49560661f19a0a40009cc9466a2234d69b371b1c0ce9cd8f6694eac895634c0e543b73d8c0287d43193b9a7344469a999ec90df1bd64eca2dc83909ecad0c338329db516a40290520007f6d242789b73055800492,
0x8426946b736ad5b29b038c4c4ce9ab286a32f313a53c518a7153780663406500018880080a9f53cbe80a29a5fc8346200045484c899182403117d2fe0b00514f8c400051699589a6762a9a22a42644dcd2faa700345202b,
0x1894cac4d33b154d1152132264609039a5f50f57f00d0283281582d6e2dce3c83a14800139d56014328d30491a14d9aed35aaf2f17b4bd59cf3aac2191f2722229f437320c650006e2dcc1c8d0000fee3c85209f1e9cc035,
0x4552d089d350254d9b88c496e4621e8d06e76d4d54461940006e1a71b511947ac5356310000a42424997a4a24554d4169a652362900101a6d33225d896e2341130d51b8a7c1ce2568e04543e24c4234b11e22148002550a4
]
private def c210_13 : List Nat := [
0x6badec7d0396fe2b0004921a00408c28dc880d50cbe58f813c2dab11a4001fd85209ef95cc292134d2465000194800829011a40b4d3291e3002f2253551f4d9b88d0188460560ac000fee5104f4272e9cc39a5364e469000,
0xfee515b569265027a132433503e0339cc3959a0605bafb40883b8f22a8000aaa6e184300a4158484932f49448aa9a81005aa4480d366039106811614800056532b134cec553445484c89b9a1940b54880b018a3c69038,
0x2303e9cacd16c018072db3734b7621219d8d431260b67314a508c831580026622668e4bc6511623291180ccd1c83e56eccea18865230b673ce94a09420b6ed0650009a3276d98fb194001642c7c98416d99189993387c8ac,
0x92cd0561012f244c8ad3299910e998e41f34d2209126c07e45b0fb99cddc0783551a2b0003735fc0e6a000a66750448241a84741cb03525ea0c5b0006e23417d039a70a1e9cd690140529d56abaf5ac5658901b62865213,
0x5224a05621a24249a6622616d62880d896e2b201c8e550eb740501199cb1c7c8aa0012da99533a682d9b88d00660e543b4701533ad68f906b10ce821848a955ce0b6000456218e41f3106670fd22403db028d0682d8004aa,
0x23201554a302c10a548486f8e048b0aa0012a0520d81b2696490aa0240416ea8d1ca3901a03516c2b090926602ddc8d8a400162900105b12ddc81b01426e554de8116c00222c4424a4548cb771a0482510ac0002a8169a6,
0xc3b89c8fe1c0c186dcd32009a13dcb0d0001581424a109e4c028b981940016ea8f36a2d8001fb1f958182048022df251842166001640b31580021f0da1b66986a4cf922afe189242467ec7f8fc8f0dd82886661a0d582012,
0x6810999b5f51ad8d43e1ac3c03c0762a9a78a4686281a0001bb035084a3543b7401e038198b39a6ccdb1b5fc358ab0f6291a18a07e8001ca392228d2000ce4490b602328c210ca0906e1be4458808fcdb8e76a8b4313133,
0x1a0120dc37c88b1007e24b1ce3bdb1b5f6a8b431561ec4c4cf0ee2923ed430e6280c024b0de27734c802684f72c3bc0056050a13d0b130732340000d022cc08074a90660d1998ca6c61207e3811940007e8ff4b0d81a5033,
0x2463496e8ca02402d3fa911940006502d34d2da20d321f94cdb05340932843085172a32800491692ef4560110f94ca51d33a6832820a871de4598100e9520cc1a3331a0d8c240fc702328003740660d199a8dc3403c074d3,
0x34f4ca68ccf8654cd128d91f037a9a0fd88568c8f24bb44d9ad0833068d51afa8d6c78988780ec54bf61ee2961074714396c4e13d04b201fa000fd9fa8f0444003051f847a193601bc0d16f28d01e3f4000aa1b036667924,
0x1de0020f41f34251400119a6403c075335fb4d0a12251b2cdd8443187b8988f8dd3a389c302de3a4e595b08f0a4e69900662840016ecd31d23487a9b58630f5694a03a474497a4b72c508002c858c3946f43123200252aee,
0x230d9819834666a35b1e2ac538a0779a71b0ce618c3d44a3ba229d3942120dc28f9a6044072ef1de000a10115df4c8075335fb4d06804828b66c77a251b2c221ed9ab3365ecb3506f892c778009a63bcdc59688165ecd599,
0xd82548ff03cddd468352840007782d523294941202464607e833092a16508610a2e569a533a64bbd750141de0019a2936c12a41c9fb1fe7e999b772640d6351d00a81a04939a1fa002dab4977a9fc3e1111fa48091f15,
0xe0cc118d816022185554151fa0001c842666ce04918e0004463c0510cc135552ae02c0698217b000558a1033068a340801f03cff93fa7c97e9ce5284925158999e1ec358770e61b300c890b1420004908f4a560aff809156,
0x37e0026843299e3746cc3d33e00252a8f091286b00790a0d70ce00023269c6d33951eb15129b59a666c000aa1b036667add24639221c331a8658003609527ec7f8fc6ee0d54680e77ecd09b3372f60b47e98e50edf80d1f8,
0x129547848ac013d0b2015386fc001fb1f958250048338001afb6332c3bc8791c3360388c9a71b036947c3187ab146e9b589866c002fd03466e99533a68670d399fe2a6fc245600a413dae19b00128125b996a81412539b,
0x1d4cd7ed343be3bf8ab9b140929a53576a810926967390000654a3238dd821167496d5099a4a23ee70301df000bb60af158d24c1aa4f6c4c13f13b20390000308519cc70c0019c33762ac49bf34eb21630e51ea37a1a99b,
0xcf4eab3c9b4cf10ff3b9df1440005024a66e844006893a3a2218e87ceba1b3a684d0707a161893be001aa626c4ec80278599ea13676c2b3be550ca95f2b8f6a0a1c03800020f52731277c004a567328491916124120e4532,
0x6f8104650001543286cccf24728c20b7c496d5099a4a23ed40300927383280041596eb20919165dabbe5c71553caa42c56602c4c2b3afdad1500979c0b42122a8da2ac154ad1859766285088a28570f61f8e5144000514f1,
0x154dd8268481b03655738199e06891916166288004896bed8f1556dc535bb141c834e28a9900f01d4ce9a0ca22c43e678aa1b2288002fd194122a8a85aa44c097b96730134650001943bc8e19fe2ae6d253376a824926b57,
0xb1441ec4c1516669d6419f99e3280b4d3371580682011440006c8db1f1131639b83e15814fa0133e00252ca1090328980b3c518a7153637023f059800a1eaa8650006a989b13b2009e85a7b0b3000288fd8ff1f84463c560,
0x6c72d877d6721f5b50791cad15b8cd81502c4c163afd7584bd23b399ec896d0cd3b446d6d1c3f1dcb20e999f2a857cae40c1440020f5ae33467c0011956c8900d137672a1cc719b0016d5a4bbd4fe1f19999baa0044e18a2,
0x1242cc2a0680cce68598006cd2a4fd8ff1f9580bd83651a3bc00142144418924a534f33c6c8aa2443bc510001fa0cc1a28dad8288169a65221265292850b28599d660c21e42805172ae8a9a054a66c658d5323f68050b35f,
0x660d14699b3f63f08899c8f1c78288fd16666c003638624586a0d587b0f966f15a6b4da9b8fd3361e4280513a6e55d15340a94ce34d325912e47720f9713cc0a93756c66c004a11660e14799b00020d23b561fa0019cb36,
0x33762883d893802cc060ef51a0d01ab6694844459800021c68778001de6fe508330680e1468b31fad8dc08fc1660003085172b1e1009c000066c0619c51a0d01ab661fe4465219b000078082f61ff0c46a0d559a670000ef,
0x93285428610a2e569a533a65c606e8fe5d4bbc0a0dd000d8e189d31bab225c8ee2392e226011e426d5628dd000d9a54a931fc0381cf18972ba977814022a16da1bf000a341a0366cca4e509fb3f46b830dfd742898cd800,
0xd6fadb5aeb47b7024c6967000a3d5a03726ecedd609b37e00158dfd3fe7a1802c802c044f2a8593ccbc1d99b000a34e81670700de508790a2e884fb3b6704d8b380051e59c0b0110731aa0a9670010f88c43d3366fc19834,
0x72ae882a201640e84ff8a16c63f0feb8106f2799c01126ead06e8006cd2a7569fb1f955f57558d5fac358eb2d6659c1a8369421e4280513fae55d13a1b8a89850dc6b8f722e4dca337522a4d4a37e05808a8593c0e543b7e,
0x56695494a5251558921231666986e80b018a3c1c0370a6670779070a60014683406ad9a54a961fe3f1802776084581c9fa5f6a0d5881401a83a0ac7c64414c298001bb62ac4f18a6b4da9b9670660d024a8d9421e428051,
0xaa4d52a89670000d01a967692cd051257144000d2836ac0148279fb166376c5107400702c4ca49431f40545f0eca1d4d03a53e1367d29b7304e4b38008630f86a0dd00084c90b2d94e0dd4b0b3000d25bbb4a4b0288000a2,
0x110ad9e398898e12ae367398d43c6337d266c00349386cd04da576c07ec7f8fc2231e03304d61aaa957304029540b3a0061e3606d43e2ce000b398d6a80ee51b384a659c00133130e5cc6800666c644912f0c0e71cb098
]
private def c210_14 : List Nat := [
0xb6048e508ca9320e39099b0015823c0380cc13509b0d51eaa9570dd87dc180b0111fe3f06d535948e0187d36a6e47c97933a18e759ab54b1d8c84d09bb1ed5ec819b24645a1ec171cd356238f63da8ae6b3a34aa1e1ce19b,
0x53e8454d9df4267200001102bc62ec8d44220014d84d5323180d2f53be002b047807019909b0d51eaa97aca402c0454fa189566fc6d2c8b667200044b99a6dcdf8003367ee188dd1a835509acda6b4da9bb95a6815299d32,
0x23d6c29900fa674d0efa13222e572349da6e3529b2cda6a77c000dd87c7ec7f8daac16cc1c44470046cef80033762883a002036254f1c82472850b7150711e186a8f5eb29008ca337e369641b91ed130e400039013cfd876,
0x1ba7ef83478a6a14426d36336aba9bb0823e8ac003bd666ce520b5f3f63fc7e111ac11e186b04090199c046a6418a8986296a98a313627454000e816734a77ce40610a2868e047872a7ee9a431a6674e994b939000083124,
0x266cd4510006c4d85072166411e03320e0008b091a2b42644c909112311e218b6187a1487eb39336184e9ba288a9520b99b0003761f1fb1fe3f0bd8da8f0c357b30445604587a2b0016c29900fa674d115913222d8916000,
0x19032000033092ccdafa852265e48aa411bb10e9900f672cdc6c0d91c94cc418935bb4d1a391f02a1843048294210a53ca624c66c000a251a72019a2a34a77ccdd8a400404e058953c838fdc780cc1363532055c16c8f92f,
0x336003348cb20c405b035f06632c0019b3a0cd1b012423c95ed8532a674d0640d888439072c442428692ac4343094dce0cb0010fa18a132279a1cab5fcce1801cb9a50ed1f63253266320c3bd984d094658c80010a613bdd,
0x2423ea1ec17336490919a2a681502c533a652e0b0aeae3005008aaa568140cd80072a184304a1734124e83741240e5999a20016c253af9a6403c24d3394c7429a3950c0e6849253667116c71b9b1f11ec8d92b270720d9a2,
0x53ea78088c62fb6d0052c8588788e00003363606c9c024848ce42132264847d0d2344b769a30fa6605408d325e2584cd800887104721c80016c2215321c839699c44a684850d443900860249d04aa94dce1c00010f909913,
0xb1277c30860900a794f8493a0cd1bb9c03448386c2c81ca6e62c8cb001c6225811372c116420e41c001098fa3446880000a618b10f120e00070249f1826c360c72c850f6cc0d1c0000e543304d632c6c1c9df00018430480,
0x3804908f5b0a654ce9a1a287c7209291594da080503950e32c003606ee3fce000042644c90b95d04be41c80d50e02a530ff432d823e4834ae16c3bc1668eeb8999a200041c83377336001468cb3f63fc7e19bb1441900101,
0x1ff0fa4ea1359ae569ad37a6c688000c642644c90b9594ebe69b8600714d947f21a6a0594eaf601e3180043e97712ec5101a6b6269b53772a47c2886609aa686300a266c214fac794c1e0dba88670318000cb0680d59a19b,
0x942a794d0490708580528f5540440b4cd9572b4dba0e00068907213226485caca75f34dc300360714d946a8fe434d46301653ab348300f1b9c006300087d2eec5106a6b6269b53772a14426a9a0152981aa8d18c83800107,
0xa670fa992132436c25a4b92464624c9610236d15a4a10a0288000c624848d071071ff0fa18a131aae5566d37a6b4d86300041c84c8c395a6e1869b4a1a6a0db8c6de51a0390700087d2ee25d8aa6b6269b53772a1443304d,
0x4339a5afbe506613d9a3608f095cd303950ed1c4b095268ce5150c81b1a046400051aac81a85b9fa8a800644928c181a91e51bc690700018c41c7f92624e3746c0d91a4b7465800c88bd463000144698659a518d4d02c200,
0x20e3fe99c31a68350d10cb0003f08f11d6ce348000d21968386411320e3fe9a35fa660ce993605d84786400024848d159071fe499b003451a6706c0d91a4b74690001dea341a0356ee8ac000cb42644dca860734838838ff,
0x1906941c037196490918ef20e3fcce36751a0d0510001dea341a035b9a3494b4ad60884c89918222ac4d31a2a6b4da9bb95742161002267cb1f21edfd0a01a4d73271de0037bf1801a688000cb226485bd0331a45f583532,
0xd01ab3438095cd10009a03be5b9a2242446224b11be3bc0043e9483641aabf51b610075824e80cdaf915887b28d1000b14406c4af8591bc1f78ef00044c88b5f6c00cc658001b63515f8c80009cc9466a14402c0628f,
0x41c002bf8c8b003bc9212319683ac158457eae06cd8987d628778006c00cdaf9012f30fa2180e1b2391732dd0228380020eb1203c0758a1de9d07f92624e0ce58c446be37c6f1135bd1040891e5cc3bc006f0b49612c120e,
0x6ec19826b0d554aba68014372c3e68a4672e4bd843332ce0cd220004aacdcc6a4a668e00242460008b019b5f20244e190dd1a836507244000cd1b025745800199b5f22a904e4443b4692c722dd02368a51da1082a1da8308,
0x8f019826b0d194ab98201461e59c19848666c81c0130c54d5314e26c5189c2980066859cc6b372ce00116033666d7c80a0b482374650d941c352198e45ba0449830f9463402084850ed4097a4a000910fd8ff1f844640478,
0x3730eeb00f5402b74680cb00065a1f01139128ed1a3f083689a85a11540006c8aab1441ec4c4b5903e05200020c4921f4cf1b2288000a40a6288d382b05affadab4977a70c3e1a251a04077a4424848c65a4a3f63fc7e480,
0x2231e1bb0a40a21982683599e3295728d2460680a4ce947334db8a200028855033666d7d200a2000cd1b024e154000513660660d199b5f51a234524cf2462aac5107b12dd9640cb8973387281a5baa1c08842946288000df,
0x24847ac0b338830fa4ec32a643786c9c8a673450c125a68869bb03551acdcb800f075339831b0022b523c98d09a32c004a232884c908336682a9270fa6e60fc1d28d66e0409b1d65fc05255c79430290004a8284288fd8ff,
0xa21982683551a042b02aa55c0680a30899cc3dcb9b948cb2268d89247628e443e196000683601964189211e024042194415fe3788dc44196000198346be4048ac3e8863647220e5ba5c008841946340003346c08b048906,
0x212d8c1a83f50ed1c0562194849e21ca36046b01dd485a4df2a4d0cc4b52b123bac465bca5e22788290004a54044901a3661440002988110488c3db3934e0ac16bfe144290659132222a9af8330a6000659fb1fe3f23c376,
0x823423c32b4021d94f0a400013586a9a402340004b6864038078de99d1096e12722f68c8f01188728d7eda21d610499da15a0d40980cb000cd1b310624847ac09564af10a4ec3260b4c9a48de3a435008d331231129a333,
0xa8b21555b402c46c0044388272079acd1de0013fc78386c365230406a04946a5b9005ec243d21960024492814469c16bfe1480cc1a33351ad8c0862a21042714ccf9a38a1128db1f07c99be26c4e32ec5107b133380d287,
0x34b21620ec1dd15cb380002205a0aaaa8d41841cb1b6fc7e0bd8006096d00d30d942a1c3083972ac642a167000bfd810112ac00299533a6877c30c800932a4c400e022c08a10008cc18502c800932a477d8ab13c614f0d8,
0x90c659038140659c003b04e94c89430da66cd25253406aa359b98d28400182b042464200d30223600139ca52504909190833032cd311b016031820cb00046ca11562ce0460a97b0666018c8612360025497b2f600182167,
0x66f8ab13629c5189c6584f236b7a680de20f0c88d80003403f882011a0a6c8d8008f0c80330cb000290fd8ff1f832cd382d7fd1e02886609a46c0901060abfc840a4001581572aa02846c0b1677a450a67a2523600019834,
0x9a041c939175df0ca9900e1bd4ce21534b4647ad12fdb42c219404d72c4c11faf92360000d00f50fc41638411a07c23c996000d999a25749cd24bd800248421b3363068508004cf60a8948f10b6cd344198341f07c946b63
]
private def c210_15 : List Nat := [
0x4f91aab1ebfc0a15034564d81818efb9aacb81c30ec140a24b6129e3a1b0cc41937f0554ad16445302caa8004fe446448a225069ca14cf44a36cbd833068ccd46b6366e04315109c4c46f14cd10238a07c1f2c4e32c27996,
0x14846c16a9194a288945562484208c6ad3f63f0fd557331abaac6afd61ac7591550160318001003d19a5fbd20c06001983409215199b9a124ce59b883271404520002aa0cc24ca10c2e558c8542aa00254b346fc0e599932,
0xc7c3b8598f8e540506650ec841c9550009fe513fb42644c2904f9ccc784107b06acdd46e26020bea555382360cc243786518ab13e29c5046c0033449c2449b333a734e9cf137128ad008cab0840ecb835013646c004a8,
0x5f54d100533a652e6da2ef02a620004cc44c372738522aa0d5469d02f6e548f8510cc1354418801403d4d188000622c4d8a8863e4f9cce7389504c39e31c90543afa25e620002c896c6e4e0cce3100029a200a672da9917b,
0x740525198800046c169a65224a0cc1880660d024b336f644d2097b672cdc8f8932360019a188016030c70582f684df2aa509e04146ab106a1598f98800077dca85209e5555b0350e6a340801e8ce638004aa31084c89b95,
0x4880027331e1041ec1ab3766824599a2c6c8d9d2422c0001041da872e0c204db504580018e8510cc134c420e0009cc94198669399a49c30cc1344da57310148279fb6ce6583b8597326e40031f638108cb000632aa98daae,
0x5a810913ca386e0446f2dd44e0018433750ea684a04201ee8e51877022ad92880067375520a4a0006e59a22c0a219826a463720003d87c6929200024469288c4889d2f6e99cf3970ec259ce24600026d2bb6732c1dc2cb99,
0x36ea1cb801a99c4152c3a30eee649824b5a1104741b9000ad14d80f44e002735b569270c3304d63485e9a20061e5ee998d4a650cb880ca70605020a8742e001ca08e44ecdd28a171301d9ce21700089520a699a2be497a87,
0x6aa34568ad00128653a17000740aaa8841c0e543b1c0344cc3baa8670fa54f2b6a524fa85bc615a2b400333baa9050700077a9fd0705209e7ed241b90660d199a8d49469d0b8824462444697b7281358f22702333651841,
0x9e0d15b28d0e60400f2a615a001dea7f4900414683406acd0aa83f372148279fb63c1443304d48c5540031d636134dc8004e6ce4cc00c6952912a1550006e4169a65225ec9419823ee54ef8510cc1342904f3f685c24955,
0x34ec7916035066a3534b37666d84084d15f389848e2ac538a313b280905569a200a67c429915500089c08930958e64208760eea1cb829d7460692c5899a16286fc322aa0005695505a6994897b25002c061983be639ca852,
0x1488188710d2362b5099132aa0b4d3291250661cad340a816100533a645c1f280c09ea958c810072a3558b1b06a1a63e0a4000bbd774b9230585752a5028045542b4b68858284802e0001dea7f49139888c781046602904f,
0x7077341a155000a92b030d0a219826836070aa95728d51e0500b11b4267e90111b001289fe90e21b28c568580f0865ca29f9484cec4ef86a8d5ac54d64966dc77b801b44226811b000a9839c7cdf1358dbace59e7b456800,
0x21c84d52b95a6880299d322c2bb88c0ad0012a0511fb1a0002511fb144438869550a21990b836070a35478ad01403c682ef5ddc84650ad000a879081615b28c5680054ae54055344005ed43d331b435299433864b07881af,
0xb378c2ceb123e6c5443236002540a21a03fc7e2a46087e8680002362b4d32cde314cac4d33b154d1ca8512aa43886a138863e56700f51a0da5521715a002544a57fb284aa8000c281a544a57fb2848d800236148568d0,
0x1fe3f1823001fc4440f1a6952b378c2ce1b96247cd8a88a3e2698b60a60006810d31c84d522a50a43400011b1b46986a4a29465543304d2e0148279fb542ad9ae01418f0c8bf20152e638002a0544050b80008f0a9429155,
0x66e0d6341a506fc60681a6144d7109ca5148001cfb9d5404bc5680053c31debb37068ce843b9d0a41d950a9f028290002f55d0704510000a76375f0a4056696c5a92b184a0cc0ad016031478371a081a544a514448c84124,
0x51eb199d31f0766ac1c0e510f62d6839eb188c2c6d0312d3c41cb5c94b3014a9011a00014dba20222254eb370ec0d63e0c7000e843304d73ae7c43893674cdc1a0b6001c2d4c05109aa5c050a4016a3c5685209ead863bd7,
0x9cc0d86818e16701059800950304fd98e00128e5121b1a0000638510cc1346800b020a3d5b28d0e61d81a03567520d8f8872780d81bb9ea06d3c4b4f1072d72534b738231c002c853ca68398767aea7d9b8140220d01aa83,
0x3833417c0f82f333c5b000536c780901106b0554eb580ec22044a9e674e79d1bb30661b898285650120598004e6ce4cc2241482d82904f18e0300528716614426a9a1480014dba20222260aa9d66e1d81a03565ec841d839,
0x760e53bb515288186380053ca7e4005b16619826aaa55c050598008f00b424998674eb8440b3000290d382b05affa73bbd69214827a231661443304d16c0480829c51a1cc1a03563e290002c853ca683b29f02807287cb7,
0x13c0adff09e0009cd9c80b018891478a29512944f18e0900e0e83d22fe0784f00064740419b3a7a44f0c700040c84c510a20011e0169a6522ce40580c448b194da8fbdf7acec5ece317b69a810bdd4d94697d068ce843b33,
0x53c3180002b7fc31c003394482cd036f43f685a5b90142317cd28338ba318004a894a8585980016631c3309ea6a0429b28d0680d59d087110ccdd23a70b62749e3494e80b41c80c6731f1a8a2476081909a195283184f000,
0x31c0480829c51a2cc1a206426cea5b2373828acc700053ca7d4d2c81660440a5b440c5e547ac650a6ac19839980ce9a8a9431c00063a732fe02c0629c1442ccbf80053ca7d4d0b3038288bf80053aa6c0881518e9cc6300b,
0x520a8d2588b5214c3f88025431d39b3925014c000530fa1fad5929b54efc525370c21804f04f18c1982697fa6b4d8c71a705aef5a4a2316c0414683406ace84389d80f2dce0a376ee81a543663f614c00273672891de9a6,
0x3ce993907306ac7c5b00053c629e8033068859330a4000190954979ced24bc8610c0819af89e066d80555816ea2780048420a8023084d426dd9ba976b029c9b0010078a7d3c02013c00136485348819614e744419000064,
0x58a04410a740660d1afb6121bc4081ae62f60019848440118426b100820fd3735804022044a9c7461cc100004d9214d220621a5e56170b8ca8882884d426ef5a497b96c208828a416c0cd99a8c11ae50630006749d04889d,
0x828d937338262080000654e60bcd389e0a413c6312a77b25da49791040803086040cd7c5b0336c02aac0b75040002422008c284dbad816c010c1e2724f004008a9f16c0001017b0209c81a03563c144330b6040001640de,
0xcebb8b58e74dc7acb59ee4d694544f0002ba0625755d40cdf87d9f894c5d8328008cc148279be39a14c0005325c0080257f524a47783bfb00352c25820406a014a6d4d9210179a72542bd981ba3d410d9988d46ad1db0c86,
0x709ea651d06754040c176278aa2418730ca000dea3b92e698acf183a0ce8444d96a29d44aeb70152fc29ee60c06db72cb746e1942904f2e616dd789e20a81909af50a6001b2b7ed5b55cfdeb6d5d562496b5d5f9db70eb0,
0xa2084429800628cb500042e372d173bd3442318003a07461349b95516c002611fb944e10fd0fe1fac51942ee3fe2a80027b04a02df2cbf6b8ad93cf1b0ec0dd8c200402d96511fa13c0023c30d0a213631c8c0169e41d83c,
0x3a0ce81a89775c16eb08540b0c863e0390149f44f000deb5191048567281860c5c0ca00136928aacce62f198106890299a5e30699318650a413cdf09e0700d93c35851602c4b8936a22a85b06140c31909ae8944800809fb
]
private def c210_16 : List Nat := [
0x4a574000348b87f0ae8003a00d58fc680ee16412a9e18c002330610c01949433933020c551d06742781a86609ac35408c603c4f1d3bab10e4c84aaa773816c2c47c13c001642aa1ca059628c60000ccc027c82a06055000,
0x376f95640e51c6b14600c00003198f8510b2a6063000925174fd97b000307569fbd5d24b57e76dc3ac33aee2d639d371eb2dc9454de3e81806edf309575e16d01b2f8ad686d1da21800037ad460ca8824415d18c74e5fac8,
0x13c002611fb70924a551093140018d04218c1465fbb15304dc2cba0cfa5ee611fb3fb2a8bf800808c3cbd8006452083b0c60007419d03512e5ef3b6e1cebb8b3a6e318db9830206dca307726add5dabf586b1d65454de3e8,
0x1f85fc001d006a0d983b2707430060bfb4276065236724e318001fa9452907f8c000062cd37181b03651109e0a413cae928672660418c00660d024b334f8d600c09712705563b511c8b14059302fe184630423145e503682,
0x2fe0d2611fb944e10fd0fa1fc3f5f2afee36b205580ae2d6cc558003a03041b1fb9447e855be52fe0023c0510cc135868c60660d235323196d614581809189849e2773eeaf1406092b8a54fe2a2fefed878c6001309c2381,
0x16c000bf86040d2d100105202a740c0245e25fc001557444dcbf80006a0d8c517b2fe84cfdca22f60001280b7cad7109f1b94d2888398a000b207b17b0a284e5158142f0d48717f000cb63d0370491e4300765305ecbd800,
0x4f6aa81b038030cde6127a098cb4fcb8670291c4f0000a66904f1a5341c60940da1b6699118d4673178418c60a413c5597b6b0741458971260ccbf851427288fdd8116c09405b5ce3717c298005903da1aa0616c1dc2ca9e,
0xb3c7e9542cae0c16c398ea40aa9c0f59f906b3ed01b28b0a087f8ab0009ed552ae06c0e00c0b115b3093ca7a3f413246f06948815fe9009a83da6f8ab000a92308610c01604f02501736d3c01808eaa19d05b12eeb84f000,
0x278d3159e307419d1a512e8ec438ab748e76a51d7a92b66a409e0001503370b8c4eb82d8ab0009d9319a5e3036c4f05109ac34558580f02c405a780700de6509e000aa94f8181620005580b4f00dc23a7a3a03040c170,
0x4beee8630004f60d81c3373a13093ccbe12e24deb9fb3f5b42e5cbc91ae1ae610b21573a68dcf1ed742e88c6014b317f685d09a0df33e733c318005b39be4102638318c001f2a7b06c0e19432d0989e80c024550a842d8b6,
0x674304d29fb477366660fa6fc4811bf1b13c0013b26334bc606d8d416c144268c604a02d3cab606e11d3d1d0182063569fb3f4a85656ae97972c2d8e6d5f73166452d6173b5b8fbd6373f5b304d65acee86b5ba3ad28a971,
0x4ec98cd2f181a83042904f37c2d826a1391a80082c620ec5341b03866e9e5eb80b40c60d7a80a16c0006084d426c36469055ea819510ad18200230aa440081b8dc8d5cf2f092113868fdc6080013c148279be18c698acf18,
0x546937a8d4440b0a2f2491b0196738522ba194000c70a66a41526d250ce62f1981068904f0b634c5678c1d06746944ba3b9b29d44380a156148279be2e67343b20691641787af50a600055ba473b528ebd495b352055800,
0x2f2435032df5c519783a0020a06028ccd14922812a809a06dc168006c64216f9036cc0cd99a6f11a061a8ac70823924545a214278000649ced8c4f1084061996fb202060cdb30640000d01ac76156001b1b2a4062780027e,
0xa60001312e6933e4404ff40c1998c9b90660fd9d27066e9c89b02d00119a3f20604c0001302025a00c0302d0520b0172760400002992e0055fec006505e69c1582d4d86937a8d4441611615821b288a42b491561904f1fc,
0x90ed501db676c840f880650001901a0354e0c7d8f0170461dc33851552190002720a6d25dece60fc134320334de05c09aa352e164320006689c12201703cbe880913e20e0832000100cdd1cb640829f409a7c066ce938136,
0xa60d01a83f4e005c11a7c590378e9ac60cacb6d083bb44d9ed1d815f440489c410a600026b260ee19d548650009c829b490fc19419b334de04d43841914d900a931210ad555adf0ec13480ec573414c0027066808c9b09b,
0x22ab98168009ccc643305300005c11aaa590150340de53eb180882d0009b24282905469139c8934e4348702d0a413c2992e69288810a740680cdab26f47204db22c10827463246d40c08400023042b21630de04200032206,
0x90cd7d34b610264396fa9ad8a2780010122ab80520004e8cd00b8235901946f03f082b193901126d2299bb384a6278000af4da0bc320004e7224179a715ed249747e3860b53a0340669c8082c81bcb180885340c651afd81,
0x5c48010b2e06ea4345580013c2ac1a0334e4ccc082c81bcb18088a490cd7d34b612604396fb98d8a2780027466805c11bed590379630111492197103bb9b2297d10d242dd4558000a21344f0340669c8082c81bcb18088a4,
0x9f21f2c22bf5787781680077fbc06a584b04084954970c80a4152739120b5a49a709e4b83f09e3862ac1a0334e4041640de58c044524866be9a5b081721ab7d731030420013a0ab02e08c33213590aa46f07658c0445229f,
0x148ca8333200660f199340116190006270b78a1cde290a98a9c0848078c8c520004deaf0d689e000cf5ded330674d137b330261909c39c7362382db9765413432000900ab82404d702cab15627c538a03200002e08d55066,
0x9a02795fa20b080b4000d61b23e21f4441fc278004899516087e02d4e810d390640f8882f8a489f2d595fdf20fe88aff88a0cd8986b0a45778019009e7ea6b4a0bf80c8002c22bf44a3659babbc4c1903f88a13c04d43841,
0x56616c2e2a9765202a904baa3540320dc34eb296dce3476770760570f8b4e3e4fd9f24d44304d75619000061804aa84f00057eb74e90640009cc179a78cd1f8645fe0c018432026925216c10ff05a9d021a7201ebd883124,
0x8cc191380ab4de04c5b0dc34eb311d8ec0f8b6e7c80f0a2135564026473a825848520d0098064000afc6aa20b08b32c11d190a2915620616c0001f03c684d00458ab00134972ccf2482900001701c08d3783e68422da009e,
0x9d2e9cf79e20c2a8c1680002e08d5009e13c0005b0ab08e9bda0017026231602cc558d0c7804e3c412d6dc7c01e2d80027002e03811a6f566b6c1f1e51e0d0a7188b0ae158eabb20a11f425b1fbfd7ff003f97ea50c5b000,
0x16c0018f4e208a1668009e3f68064290d6bc0ee7bc77274278004aa9244384f0009132a0fd8640000b4d402967a1fc402220c86a417a3b0f8882f8abfbe42da0109e4e0b00558471e09bda02db02623007acc68612d48130,
0x7e1905b09e18d4cc1ad349f6cb5cc03b1bc1fc4008b9f417c60b3a6a42104f000490d259a09b1bc0019ece20fe2002cd001831cd5813a680eb5d883b128d09a88a118c0015abb22743040031e9cc0d44009e13c00028865,
0x4348723a406e00899922ca58a100c10002d8fc1fb9244391d2fa6d44045b00090a4391d20370044d7d2e2402461b50b60009c00b80e0469bc4f1a80520f95fb3d684882c258290a8f1b3b5e2064097089e0009cd3902f,
0x117229a13573f60cd1cb7870444c5b0000ee1d9532ad0b6135958c10009bc1e0336811dd9488b6841059204d9c4165530c116c2d80024867aef699833a689bd99813d8e9f43b876082a995685b09acac7d800925214fd8c6,
0xbfd7ff003f9286538a7bcf1f6002594d23f62d80009e16c6a014abf67a3551007f156cc6c226f05f6080b81318c2913ead421a104e8c8a5560544f0004e60bc218644e403c070c621a3ec3f88016c04d3e841182ad5d9015,
0x8ac7c3b8597323ec0009e1b869d120d84e66a014b3d476201105f1be43ec55a6f02e04d5dad41e0b6c0790055a789d947c11812da189e0001dc2cce32000013801701c9bd6d83e1e0d0845bb20ee795d6ab0114d0c25b1f
]
private def c210_17 : List Nat := [
0x3f6be8809136dc4b80035e6ce404832fa25c0007d8d59a47ed4b2e42140015f8b61b83ec002734e40bc1f8c60c89f50310d21ca840e0fb1168e9a103b214c458804d0380002ca00638db1b51133f04617110a000d001dcac,
0x4fa9c82080f684a98458770b2e64178004dea845580f4e69c8218fb000428d40ab1f69bc6aa2002f349989fb34e290520004e61901790a0009c00b80e0469bc0e1a807cd088512e038002428c63f66a65e1410008f08712e,
0x1481fdcc88b6ae8e5bc3822260700024877accdcc9301480013801701c08d3903563ec783b8510ceaa41780067b0083fa222820705220621a4387d8170260bc55b1a09412da1370116801ccb110ee1355181c0009cc17843,
0x6a189b07e27c218a317e29c558af1662dc5cfc4e31c77e0facca82f00005c070235549c83306806ae69a50a105a0001685209e2780e0290554cd3990a18d4d10310d05e0d019a724de03c0701354c9f43b84156c056451fb,
0xcac7d03213344dd40b8008fc70c16a740680cd393330a6043188609018c02402f554c800985b50eabade04109a13adecfab7c23c50b59a5343a86978292f35e63b615c0b4006050cd8199539ac0f8382d88f124239ccb54,
0xc0f82029e0904600112a4157f21ac25820ca0031360fc4f84308e28c5efc714e12c5d8ab15e13c5a14c002bc5a4b406f82f0013988f85109a239920416ae4cd568770ceaa4118004e83780b80e046e61cca720a21dc1f835,
0xca0015b0a40a6003638770ecab4268696560bc002850900bf0506566e08ce185340c650fdc8622a44e21c3e1d03ace42dd23c045730230013988f86611c251540770ece8dce0980a600194823c1d8c42d85cc60aa702e06,
0x384aadab3d0520a8d2588a669cd2434977b6269a1a7b143201685209e4280b8340669c99980f01c0401181350e104179c30a61dc3b06540c16cca32b3f684dafc3e22a36621c8a1c80456e80400047c473577382504c3a3,
0x1005c0027f3166a4150032528ec3da202517c59edf2444b35650db1cc3a9662bb032b6c04013bfd7ff003f9286fd4ea1d554e04c002a08ca774098009c538ceeaa754016c0400004002095801afea4948d8004201094d32,
0x574e65acd893546aec502140c84e5dc3d1b766169d97040002449fa3f3326658db0420019ca25040819fda139763486a2ff57b7a6f5020001226545823f434ac249f996ae8d58200011f896b399fe1f00e0003520a966aca,
0x660f28f3426801f04788574e08c000178f0a2e3f05109a5d81b0660c0c9e4046a54f6581d5e60b6c62f3b9b34962019de80404a186b391802827e82140c84d0caf504000254365b9a0840057f4e960011020440214432b7,
0x25a00d9cf184404a15d2b71d46915d80803a02000020032074169a91af1e23f287046144268664e8aba3500b61a0e817a06426bd7830dd382080004a8042348fd0ff6080bc002cd594b307302d0011e23f2870a219a3503a,
0xbe1742bbb30ba001502a43ba14c004788fc144268668d4a8155008a6816011928016c3598833a674c85102f074a1d9381906ca2c118000a60640e8234e808c0027254e5d81b05b9fb3f8430a067214c0007b33008000020,
0x36064ea27a54e0dc2e278554088040000fa88494b394404a15b82300008cd482a59ab2816d1e1a83a80d819250aec0ba7206cd0c430856800dc23b420a61742884d3baaa95393c0b615c2b4fd74a100474f002e0023cab1,
0xb129d196cfb0f8881cd58a06e2115d0766a33f1cdd964301a10d3213566a80981bb2f22acc23287e04c0002d3e7116199f23f6b4e550220260000982c34a0801181725a00d9cf184404a15d2b71cc3a8298d7348b315d808,
0xa8350ea254576eee5dc0bc02e0019dd0413e19400288542cec0b81b26b3f43b482a064f02e80005aa5c6a8dcb136280baab427288fda9686405c00022274759cc9fb42d0c80b8009c4e554c3983496201a0351011784608b,
0x426089558650007ed4b4af864434833670ba00198c5e672692c403406ae513a01706ecbc3985d0ca1999347707408942817000a849a8d16b61940002d50ea5c6a8dc07562720d8a3f685a1905d0001743306764c1940bd40,
0x21400171cb32106b22fc9d864b346d0fb0000b5438d71b81001d0aec827ed0b45f86437c0009e1906901a01b148378006f495e7ec6e80091528cfd0c8000e6e7e88615c000168651b8290003176301d84f0004e8176511d6,
0x363746410d1480006fd32a67479a18174402142690a1bad00868c86bc06c808a490c0f052000e30adc6a0df001479a188610aec40b80002614426817440ae86e90d1bc37c0d90a5c72cc7d908358693228130007ecfd4a2,
0x25c4d4d2a2267a04c002cd05a36c0d8b61904ac9a80008c1308f836088c7c9700021a45657af03f64ac0046502e0d8520004fe190d28360274d05203723e692998dfa6404c0051e686d004291f0002906b9a459a0b40b8d4,
0x292001a112e09a4d4850c81ae371af01b0ca40555c862720f1a006500005c1b038650cb82d92e0004a41198b34a29000013032074521a54449fd9e82a026000168d51aeaec6f9f401ea98520004e404cd482aa3c401100a4,
0x1f43f8d9c542b20013f86500637c6b82d0360653d28b06e0d88f86500004c320dd2568183283723ecb81b05b652194000dc1b4b34a78004e40d13a05d944758898225eeabd0194d00007407a745760cc7564159c7ec7cc33,
0x1d4aecac80337a9e81b84c23ed0197a7865a0db3e87604414538a9f074c90ae92b401264328002bb2bd0115d0007ed194bc4b65740001357a2d93912b2b21182611f65e0d82267d4de5041d20664c5640013591528c0b9fb,
0xb1404c320c1a674d0098001a8355668d4000ae86e92b40c3041bb2e0b681594c3206a429968c10003041b0344e8074a685109a378608004e40640e80f05a9d060949090cb860800a3c401102ba0ca6a416acd0360646d8e6,
0x12a0109fb1bc0014681903aa1c328de3ad289f280b426135558650007ec60b3649490618dd9b15c62c48de0000cd4b432b14406c4c375826a8608009507ed013638750c4819165e619400065054692c427f1bf62401d32,
0x9510e90b0de0000d42128d50e064608000ca0d81a0351bc3040c80a8f4300a4a9686441c831015e2d9c8686500128b7a11321abddb39082070c8a480050e525f280b018134852ab0cc84e35ca2182304001d650a7ec60949,
0x7c0b49ab420371e63288b0ec181d90080000805201334a8893fb3d05404c0014f1a804c943316720a8d258844a4b53f86506e30596b2f09a4286f149074a1d9200a0cc84d50ca440c70618813000cd920c966c4858a4800,
0xca0500ca7a4e404c1b48002600143aae02637d3d0d61ae05498c2d598e9c0fc95bfa6b83280001a9d00983664647c1e013000a364a80fa03c19fe8130000202904f0260a4161bd4fe62cd49296621ed1012867a9bc40222,
0x50e07c2128e026001a10137f684c32cafe0d2ec7f8db1900500ca7a9469c80692322a0d8bb2746f247c1e013000a8943aae0c007d392bd06c6b98c32323eb310003c1af2d13a00d19000086a061905c032800951224888fc,
0x51a0d0bb0211800840001903aab80582f066c1c1c3fd9404797b19c3820bc000df91203488a740680cd45b0701eff7830420014783e12802600c0c27a06ed053c085260e9c098000260dc8fb4106c21546bab74e0649f930,
0x40cd6dcf1300420006f80d4e80d14581901ea8832a060840025404261a3014736502c490a12f68627041780004284c17b0d0ca435034a32e0084007065eb0c4e086500037c3280d95e9d38303401ea2c178009501098682f,
0x4e8a895608603b00830cca4e4af5573a535c4f20b4f005e00006a7408e47dc30442489c92daf601e0840027f8f0070d285109a1986a0133480849680367237c940130000841b8c105e84c2112861b1799ca8e9481950ca54
]
private def c210_18 : List Nat := [
0x74ee74308500b8ca4280004f09b80a84200062d9e80d4e811c8fb4108822d3934201e1314002f00134a448ff1f8084c582f06e1308fca070ce141b016248461392fd0320840026e68406c0a9315992817d83808e7e118b43,
0x240c04600004e40640eacc4e8aeef28e608e3d88fb4110a22c4784201f6a02853a8054e55604d09d78431aa48f536d958150b6a1a7e1b0bc494ef1de41808ca4f91389f140920ff28a65ce2d2b08400257e456c842060000,
0x12f07fb8570e460902f322200257c3786c420600006841081b11f08e9d00e80d57a37d370e2a4806c600c82224d426aa2558818210009c4ac4ea9350012f2238ff2220008091391a320004af908434829016cf1388d106,
0x5491e90304e55808400101226db0ac80095eb988694d0004d62844f24852400101226449b613500037c642781c24c0605f64657d6fa11121d142278ff248e14fd118548516e5db740d732dc2acb9c142e79c5ba102ae8850,
0x840002123270c96dc0cbc2224687f923032e157b1fa1fc096714725de7fc1280095e8082100005e696db14f59a36c1084206e1308fb4106c2153901903ab313a2bb1cc6e02800fb50a380a94929a8c8889598a03fdc29fa,
0x14804cd482aa3c1f110128be37caf982125a00cde81834a9e8a7acd1be0dc2652423ed053c03610a058982bb1ec384128c81808c82110e8a113c7fb853f4a9102a069f804c004bc2223fc0cb853f4a923905c0b6e9e7e402,
0x8e2aca7acd6823a842b430961114000f5140549834d042096fb2324677d4acb85be8dc8fd60454980eff5ffc018068de020260025794dbaa4d4128009a52c87fdf6464e15c3df52303f8905f45fa514ae16081a08400020,
0x4fe6f4d48b6042000100a4a3c0841280337a0601ba6e042000321a959a2d86d82500047da08210066f46f8361ae574108000c86a41795d06c084000133500a41627f3166f4d492901acc43da202517c59ea705817caf9a22,
0x54c300d4ca22143e8972f240c138002cd8a03a8600001bfc606bd243971402800095e13007aa640c4b95684d09c0006ff1819035e920e11801300027f05e0bc001a544462d9e92909600198d1e2520b0c5842000084d402c,
0x1909b86bd2406e9e00b2bb0983d8fdcbc8a04382600005e1381c03768605c428860a2135d989e0a00353a0470799048564542c1380027a03605555a134012342800023ed041b2720320755da74370138fda322b214007da8,
0x6ca508924316cc41f70034dbcd8c8b02500037c1280304a0002107b4404a02594f0421301782c148138800210009fcc59413524a40690e59acf417abb4e02ac7b0476822151d3432b2110605d53f60bc0000337a0606ff18,
0x5820e8733646cf0dc8d0420010c61a1c1c81b21b158e0700006f80301b6253a58a0680cd4581901e0bcfd90ac83288aa8381f444d942f26f080c1780095f0c886908baad9089837182e0997a1605e000129286724b6541fb,
0x6ed9c2629620d0c821000944dec9058e8650dec79c1207646c95938370720d0cf09800025b2f42d0ca1bb6220c3a9b3c3c35812c004310704041c0009444848983821a1081b035954cb405a138ee12c0028bbaa06419a87,
0xb1362a19431210434870500680d81a87b52c8581bb2f0700025104c6f6461b3b7f0741ec0028bbaad900c83a50e140002cd59c3e4270000180297f042001c601c10d21c1081c000b20906c7b36b1c12c000420680d81a84b,
0x7a0e4109066fc7e118cef042002dd124246df87791804200244b65250cc6c4142b130c6c50130000229c0130a413c10829054692c427f34a53c6a02505e4a19c92d0960e0fd90a944f94908fa954bf81b01951602000038,
0x14789402101a9d024b43070a90309809001527185b562eb89c0210001443318007000030a0530138c2a02f0012ee8c1fa01ea91588610b66027185404a0015d0218d47783305454938c2dab103afa95da051e916810800,
0xf63e9be37e3564822107b001104779ab246e183d8009763e8fd43d5481842804907a0d14681d01fbea8c0500009d00e80d4e4ac55d035bcc39ef3de80a00da40022600beef481bbd4af8280004f8ddc1c9206f9108d5850,
0x2475409800b70d5449fd5272c2ac002a473418060000976140fd128548ce59b060124e68558000920f41c034548a3430860a03201cd138698d60490a40009d00e80d4e4ae83dc6a4de1981b2a4562a15018226001ec00039,
0x51a0d42807b25002a2f2ce09d2fd6d0ed1e43047f0fa88004c000ef60848ea800b70d546405527facd14080d274aa9cc0661820025d8501f402a1eace09c3b56d0500002ac3d928672cd8490c00a2134fd06661a3be35304,
0x64e6b828000a3c4a010a0695f2ec7f0fa3f444c282740920f5bd8251fe0940001d01aa355885b9c68002a46a072da1b58360a000152066070a813a00d042002540133f63f07f81c04362299d89a69628520ab072a1c0d819,
0x426c348d8210012ee188fe1f47e889c3d548300308600a04a19c89213ecd81ca87036064052b1454b38271e75b41400027403a03546ab1574bc01a8e70a00e54381b5b478193836366702221200a00023527c3bc76c1b2bd,
0x32c140003186e08005580006c1158f87b000141a181710c13593039080a168213c0a00001b0454de0e543b260379f67e4fd1002119e0500012ec6ecaf3f40340ba740920940001c04b62299d89a696285205021a81952021,
0x1e06d8d28d604100843136de8001280055a065469b15aeaf6d1225b46c39a684062642880a016f64280036b6de3bc8c10a0009f01bb186e040500c961be0013a01d01aa34282060f6d0c0b88510c14426b417661d855837,
0x3583ae562bd0457a9585e9bcd7a2f38df0009f1428228eeac01bde60bb79e4b5e822710d808f3bd2b5ef50ab0014788012804a434870500920f5a181710a2182884d682eced08761be0355d8f421481855a130cc5f951837,
0xa14110df226dee431fb1be002218f33e63ac73ad75a77ab4c81b605a30845e9d35a2dbd5e8d37a2905de7d39a8af369ed3fa8350bbb768ee8590df0002ac1ca8703637c8537f3f61747d8ab0004607d43221400221b02,
0xba0017d2f70444223bc443566cd6b91100110d810eb210af6221b31be000558df072a1c0d911214dfcfd85d1f62ac004436047cc75e8c57ba2ef5699d157a74d6a2bd1a6ef3e9cbcda795969fd4019b50bbb768ee859111,
0x864434904336ce1387980a01810943a160726bdcca8566cb4c9807b0007ecfd4aa7ca1ec0027403a03546aba2563741aea521da90558364de0e54381b1be44c2eafa222089032130f6e55578770dd1785705d0007ec2e8fb,
0xbf4e61098dd0010c4fdc925e40d80ca8d15c0025d90d23603c0528d50e0d41b0394f8cd19b5fa120819cc31a0cc2ac0007b9764348711b8863bc0780a0183cd43caa0727ec692858646bc842d36040543d8002424283dc31,
0xb114cec4d34b141742483d068a3407da80f644dbd9fb8637540980097646c8687b0001749445e6728943d8ab2424285710d1ba0640784e8667ecfd2fe7ca1740028d06ccd06e83950e06c0504e88ab68d98dd000cd93e090,
0x56275d6cabd5b402c79ad805e0013e32301a150600250f84a280cb24e808d1a0a46de0bc11800672cd8490250012153a2c01f83be2092336ae181180009a19993b230720840014f046b378c1a944c35e9901304214827825,
0x20c08c0001c8cc1864002105ea1c1ca7c646150119286720943e8c00420002e81f04609a42f06046002544b20463f07fd8a6080560a929b12302c40259c73903e05b270eb811800562af4eb85d0012d8948230460000d819,
0xc2f6b2e3d17046000109a90553328f1284d84a5a188568211c232741a407406abd4de0e59e02305e4183d8a440c80270021000accebaa454013433b2614800242b744621ec000ef246436193684620bc004b24628d1b5b7e
]
private def c210_19 : List Nat := [
0x4d1c41180096408cd482a999479360fc252035378396788c5bf12420d6e9b44445a4424113000f60000e466dcc174ebee509a1995380d02c9b162cb6ba96c6d4e191c87633b6e15739d77101bce9b8d4cee4b8b862d55c6,
0x1cb4ce225342123066430d3aeac4558006ca5083d8008e375383532014c3699a87a680e46002505e002d927403a9c95e8453661ec119a90553328f26c2520353783967829017a06548a8033023001214cd8fc05e0bc00023,
0x5f9db70826cebb8a54674dc7b903dead1f83ff576afd61ac75951578b9605581903aa1e54bd207241ae9c5a04b4c872d338894d12cb9c0420014684515762ac4e5ccb796b2cbe1376ac4eba0398e2ac004b61df10699123,
0x57a0bc269fa91209886a13054acd5626c3ae06c9480d541382450670ae6582b8005481741780090a3e8fd0fe5481740c81d5e52413a2f3072124921146f408c0002109208c9451e672cd015588cba1f40e466dcc184306e5,
0xba002490570ae0001e9800700942a0c004a002389faba83fe99533a683001283950e0640528d9280d42b80004615c2483d0ba09815047a3c9b094b43682214118009643e8fd0fe05e0640eafc5fa4908a37a0ba0013a01d,
0xd42ee82bab055e199da65e16597dddbf483906cf99cf185336081660ba000110165f415c004855e87ec1180004208c9451e6720a83e81c8cc1841285704d2a03d9fa1fc3f02e81d952f488345a8883941080056275d01cc8,
0xba0000bba2762114ebd0455e4e8228000c84348705d3f62ad3e00d02d2d962a011c8a6e6684d036a642e800072a1c0db02915334841ac8890dc808ab000c066668cd3442345e9b889a2b4e105203a8b4ee9e89fa7f50660,
0x9b00b9291640026637b954898fa1012f207da29c856890920a3fb473ded15a115c0005b0643521900027257a0d0d8a6c580034558004e8075392bdd3238c2e9a90542da8f26c2520348026f072cf04204509ac998e206,
0x3520aa660b23f6144268c003e0005705109a07cfd8c0069754809c88644490b2e6644054332ab03e001366452528588032255a19860000998dee551f42f207d56a4203e000571fb1640d2ea9012f272007912568b980a8ae,
0x1644a4249004e8114068844decf01c850000318868500680d53a0510440582ba6f9867ec1ca870372ce451ac0a0001579d763e1654db952521440051e4d82c894849200140280000461748690e0920f5378ab0320756001f,
0x3e00143b7b3f685934834081479364fd252219a18500009c95e8e30a0135099fa90a4342883d0721759232608c851b38460009bc288ab4e81440003950ec900d83b9141740026f6c4058842ab5c606c288000a00aa8f26c,
0x64c8502e80020244e19301938174004928e27ec288009507ee3887b0a00013e3362657e848046097a090331f0ee165cc8460012a1e91fb86517c23000d461900f9132421180c81d4e81241eb7a0a00a8238b24d013509aad,
0xdc243503675dc59d371ee40bbab4fdeaed5fac358eb2d67455e2eb4378550b76b578fad899241860be8ab8460001743204d64cc910e03b6ce174002b47ca4e9cc5344034ce4cd320c80002e8578eeac15a03b406135b3b01,
0x541f42301903aa1c1ca7c66c140248340ba12c431fb924dec8701f000839af8860012a0fdb636ca4588d2fd0ba0019a0500a37e8482068ce1dc2cb990a00014683406acd02303950fadc0d80a5031a3736e50a16a028e76,
0x260013a01d01b7f53926f072cf04204509ac719320642608c118000421241eb434de21455b4101e11c0e4660712fd91c800a84e271bae0b60840027403a036fe82f4de0e45206654ea80eb8210000842904f03e4a28f339,
0x88805c0001dbfa75d5886654e4c80681666cb141c8e450eb1c0d81f0009d1e95566cb55c0b8000263606c9a544407c6b9a444325c3e1284d80842904f16c4001184907ad0c0ba6f10a1345580d68206407aa608eab463206,
0x89eb1cd6025000cd93e1320460013a556aae0841ca8703202946a8106a084003364f824120dfa6be81a338770b2e64108009507edb336524807c0001c8cc184cc82566807d3a017aac09aabc93248478830c388513472da8,
0x42076fea8d1c60d41183950e06c12d56cd402aabe69b511a3346e63af99f72826cedb8486a06cebb8958674dc608b724d4a2a1909f13d09aedc0f800924d80cd9248880980057f18d6008690eb04b8e4549c88962880d89,
0x961228d601700007cfda316fa07c0043a0f6d988412060207c0001c8cd05430aaa02e000098d5ab0882c20d4a3d1799c8d81b2694151a4b101f40b85209e07c2483ddc00d19b28d032175208863f7249bd90e0260019a01f,
0xe301f1101281b0364d2a224d80a8d26f2572391628170920f41a27c68a4c1ad5a1b4568c0e0c603e5e4875d56f67ec02000405168fd90870807c0001c8cc1845501c0009c00e8160449bc1cb4702e1440f97921a4382b9fb,
0x1940c40b2790100014580802c035478310775826527a0180528a287080020002a75540301128f0620ee652a80e616c35b1f2ec0200046a64605818a8f00e0002adf0cd99ac02009258014038c70100b8d30200264b401b39,
0x380015381302e3706d2d95b8796f7aa8bdc162f6b89bd84a6f5a9c026002d7ad035605c000133e23de3e433e2a706520130010ee641e63cec7e3e05b026000cdc338623906c0d95ba0480001202c3280480001007807560,
0x866654a406a0700031964601d030326ec865908730d720d86013001296543d224649003808348025478310775800800c5160d40910860004c0681c0b007d024e77101f804000539c5435ca35320500f8008f881439b1f,
0x300556050e0c41d72194608c0012521add8110000640c2b032750e04035a8b71c0d4978af690244108009491f0e09250e720d8f81601a8180948d348048002aa02003005a8b54ea3c1883b038aa03985b0d6c7cbb020,
0x8720800043186b628e0d899488494e0132554d69b537716e2043b8c3da7ad62813001b70a78f458c04c0047ce2a16e522a1383631b758d3490c4090004fe0140312a8fcef433074010fed09813040084110230252910c808,
0xb117ac09decb1a422f6d8c6017b8a7def58c04c005148f86938a86b947290e0c31b1a816c61700460015500c01607947a8b54e0c41b82006a5da6506b550080000120b1328351a4b10c9ecb013b1a422c614f8a605c7c9e7,
0x43249a3e0739060480b00d51f3101b9a40472da190da0240015500b03ca3d5383106edc0091a48652746d1e55b2048004a5950f489192400f6381001601aa3c18837ac00300f28b0260c01aa87db601c000230b13280f9a4,
0x1e802d630120011f83307400efed098120640c2b032750e0300586b51e0dc098149464948eb0400e00154219038c114691e021c69502060260000900c6195815506b0620db90a8d01ea790049924a475c2812001290e0925,
0xb7401962a771e26d2b83626c26099b5a86b2b5a1ba8356814839a44091080f800874048924a487641c750f691ab29689a41e802d6301c001288093fb9fe20dc8a1294dc6c828130010e88c1206fd0eecb0ea1ed14d688d7,
0x426a81032f55d041c090009fec944186b72208c0043a876490100001d43d9652d11ae3d005ac6038002510124276a192b7f418048002830260700f866426a825220620eba0098009fe8983f0835940b5c88ea3ba14c3986b,
0x20a0a80071524728c13000944095fd8230260c1094a6e364141280087448109118876df8f68308f804c3a0580f0a7e3100b348a41630371e92065e45203c42145c3835c094004ff9f820c098000260c81801203808011866,
0x93e42cc91622ae5a21502e0000bb8aca45da41c170008f81603c0b18c402cd2290538b1818837bd77bc7a3239472aef658e23007af6edc6fca2ef7108326630e718505c0027f82302620c18073a0026dad03704d29b8dc3a
]
private def c210_20 : List Nat := [
0xcc1d0175a84260be522f50640c086d60646c9e51aed0161acf08372029e0c91a406a55cb42c1516589ef933270d4e7f083024000929075da0bc0043a04048c920ea05c0c818560646df805d8e23045ac7ca36056401bc34,
0x4a0017943403793a40e4d27992f25649c90ed8a9940a14094005605540c54735a2600480000725a00c0371829e36c0900c0140943a30c3c2b31608d700e0027f8131061cc35d0061826cf735adf80c4128000240601282a,
0x24004dbf43b0cc1d0185961d47b5c7012016a38188376473fac7025a70062c7d39b214ee1a53c2194f655bb627854ca050a04a00229aa044c35c7a5cb0c1256e65ce04a422e7c38ba06bae8ac18a206c85c81e14550c7c0a,
0x4604d1307eb2c1cd094bca010dc4d8e63bad696603106e06c0cd976f52a93d28bb31638d24548647b88282ab1f646c9593b290720dd952ae5a067bb6850f7df89404725bd2f3c504a001502a70b60a8004a88744b509118,
0xa140e00047e25b3fc1181344c0c2cb073a0026d2bb5a0620dc175a803e0613d0263490c88090586f2b4750e686ab3086d97959663851542c148c0f80059407ceec6a03e0021d45304c06017000944096d43fb2271f896cff,
0x55418005839426819742f520e0e40043a04048c920ea3dab2965a261ae3e61990707b2901cf1571c0e400032061405bf49522c6ca1c03d000a3a524ad06246280b7e278e4c4908e11e0e1db3be2e85d45a3d4072000a0153,
0x3da0f40584051c9e0190303480d593a8b3c20656083d0000c41bb23b1d4e6c7d3bb210d0844381c21038ab8ea794f5db140782fe130040000e0e51818028a1d609ae080002b0031064a380b4837a41603c0b107a0015046a,
0x604219386b71d4f29ed3ea7f0720d41b19e07c0010705f23574014348819512c13c211c00437cf964b3dd94839654abbb628011483ec883681869bc0a3a1180048d864690228000620c9474a402a0bc20000874080918ea,
0x273fc118730d689a8030c5440b56609b0bc1707335a6597ecb5972a10fe0a503900128a542122304b57f2f2026426b038406c0940002503e1983a039a700f6d421308158191d8ed014e6c7e7fa77642c8e7e08c11e522f5,
0x20d6275cca9b11ae80728b054a9c1b38e71215a7f1ffd764f1806bc7260e08eebd11c23ddb43c872d49ad1742ea3d076c0007a002b02aa062035e94a970c4781c800e3036d1181f0140e43a30c3c2b05660d703e0023f12d,
0x51c1ac92a1902ac865183a0720025403901802c1500d7a52a61d1061ad0c8150005411a83003d7a40394582a54e0d9c73890ad3f89e3930702484708f76cef9a935a2e85d45a3d40540021d2251ac36e192cd59c13ac56b8,
0x768fc5a0b2750e724648ce12023097be709a0001883251c12c000477121cc35b2706129241a190920029a200a66dbc238005411a90358e0cabd46b9a420e0b76e0196dea2c1b03d001581550310640d94581901ea1d574a4,
0x5c0200000834b62c0392c00a53c0f8032534ca3f0660e80a9fda1307203005da807b4e00684b646126c753924763e9dd9009a1cc35b2706129241a1900e001c73899fd4f29a0584014f69f53376aeda9fb6e1750701b83a,
0x64a6c4ca894a706c410625807c22032096a2e5200b03a0657eaae41807c0056064602c1e28e682e181811d64f0f0359ad71d0dd1f81f0011f8968060273fc11a7f0e689841d9634ae496694f13636e1d35a4240de51257,
0x51c9e018003252c9d43ca851f2803581b03248c9212c71ce267f28b6822411f88f49a92c11918df67041500d25ebd9a890844b0e2699b1046001502a70c0159c982a000c08844bb86b0d0750230010e86b0db865c602758a,
0x9d4e9c1d09c1193bdc61330b73d01c80005420c9607f102d5a3e0fd126161c0b8805c69019c311973a90206a260e58170009bcc541700071ce24985346834cc150009452a012a120060663e29e0b00940056064602c1983c,
0x757506a10120018c8986339d4c541983d000e380912d0fabf5c48190b11f00900094928c83aed2534c8170730d6ab81e8830fe205ab0ad12616e778cb0740b8000393494ce18d344b6815c4080474d681e8006d8d0525930,
0x96a3d9183c046002b00328f81614f129712e21ded37a6c07c0027f34a53c0f8230901101904b51602d5501602a0949192405c8488c0121064b0408fd6ad1f1c08930b01e31ba9ec6c00c94e355fae2aa003d6b227c4cb50,
0x4f00553d03a50e018de9a5e3078560acc1ae020000cb6421a8118000240140312aa6b2965412304602c08d6055407c240440641cc35f1504ca2d574a420ebb49482507220c40bbd6ad4d9ebd3702400019cda19616c12800,
0x6460b8000130175815503208129094d324320aa3e12c02600025a8e93ec8c1811d0669e18b803a6480143a8f0360140cda860411db59160260023f01325a048000080cc1d00900c014c32b02aa0d61202203251603c11833,
0x601a7fb924fe8984189b34ab35ad14f0780b81bc6a3dc0613d1a4068a2d9605c0dea880d01954cb200f013000048330747f684c17013018c32b02aa0880c94582301e0ce46a78400a789638971c1f49835a0240001883c,
0xdee1b82605c000098747f684d8602e04602eb02aa55c1101904002aa2e5212920a4950cca30728182d8cbb1c0cec7b6c6d36408f1a5868fdc098002fc4aa6d38b7180e49809112ed501c800096a39938300460023f12d,
0x6aa2c0447d512064040000200793fc7f34a4b78c39172488c418976ac0200047800e020090730d604c3347e25a00c034ff7249fd1308313669566b5a29e7741883c06eb280c27a068a2d9605b54406ad402e22645651807,
0x140347b0340014581225ae45c908310225dab0130011ee3f81d0240000400b8fa4b1c74fc9fc4b43e8821242823fb9303a4e945b596800d40400051c0c0040032531ee3f92c01ce3a7e28b1240d5c9b4112002000278,
0x6800e8500d7a673ea7f532e30b04f70e635c0e5209d64a930d083852420f4004a8875321009089680e4000080bc0b896b917244b03f88112ee2dc789010e1bda047c06a0200047b8fe4b1c74fc0fa201c4b8c0b44c95082e,
0xbc7b95800b02c0f5009d69500b8004b497281c1e80065c1c43801306c0200600a5120c01e92d006091c8b92e304b04bc7ddf8e3cf706f8f2c841d0080011ee3f812258e3a7e2250fa208493897274d02d132120c867e82d,
0x3d3aa353aca03163e40d902650de1a10c21128c8c193318640c2bdc07a0023d92c71d3f11287d104249c4b42a681682c9a4a6604e3f812a640d78c4fd1413f81700c014a25608e635c0e520c378690d88402e0000ba3d05c,
0x583506a004f000e484bb8f0b81bdc58400180937e1ee3d11e46804924283e1c04d00127a53849000a85531320800019147db1c03005f08026e484bb8f07b1f1540350309e81e8000f41683509e538c98d26aa58daa7531ab,
0x65cd042f0d105c0001e03365cd04380907260b8000080620dc1712d006e478c0832581fc408db07a1342c8750e41b8df708530e3cd200b127bf1a88f606013c1204943e81e1a8080011f03d1f78f33e80c139596ea073542,
0x301342c8750dca75c787a126c85a8830010001c909771ed602e06f068e2c2027b0181340004806ccb9ab07112ee4824000645c381e8008f64b1c74fc0fa200410927121682c82e6420c81832250e06545834684d0c1b8a0,
0xaa23e2b605c0c03809250f4080a13c9020b80007a0b4e254e0873d2e4d65131a712069c838a76eda9e53d09a0015447c56c0c03828725e051a94812780b80001a4fe694a780805c4b401b911064b03f881091c381ec69,
0x768fc5fe3cac1d84f07e12c221480028fb840ec1707a0b5329c4a9c3481f43f087b86e4ee208e6a4134955357194de9b349446b14ec1ab0a0500a350a7f0fd453851000ed9df1742ea2d1ea0500009fcd294f58c6ac2684d
]
private def c210_21 : List Nat := [
0x6a9e53d03b0a200147a870760524081e01aa2d3d03509a001c74fe09a00c94a8f7120ec2c02e05c0002892d00c9fcd2f181b688c2905a62ee24d207e92a0d54703b09a134002a8a714e69dd3ca7b4f9db3b5a7e500a88ba,
0x6ac24c2900051e14ac4d8a8630c90310c7a50cc0684e02e36c7cc4a59405c0029c58d7aef79e9bd97b6f717d0a41480038c716e20438530014de9b535db8421033b0600078290005511f15b0300e013496803030d4449b58,
0xb1c0300582e1068903f88177a6942887a0b4c5cd25880a74dee5d36b994d6e701725a00d4e2c6bd77bcf485251c0ecd5dec5957b6c7818bdd64240c3786807884206b9ea2d7fdd0230482e8b7e326738c282e0000c01ab51,
0xa3c05aa9e420582885a53c4a5c4a240fe205de85334a0d94580f0aac5671340c658cf1ae36c6e15a533866da414288007a43f509b800ac000d2588b1362a18c3240cf482a8008f8cbd9080a0e0a1e4083a0a20019147d,
0xc0e4c288000bad6830090118e30320009fb20d9781d0e0a2c2e8361413f82880005c0c41905125a00c0327f34a0db8c28b4461580629e0b0cbc3805d106d584b937a080b80038e6b424047b930ba00025c7c0161694f056,
0x90406d438752644c5c9875000a84168a21aeb04d71e1072a683a8000e4144052870613f5978700ba208490a07273f8480366a8a2c9b8510001e82d05d7121f4390000a20c8184fe50e065458350c81f440092140d0468890,
0xea18150d38a734ee9e53d76ced45d0bf14af283a8000f72080d875252034bf38905a35c424310f8818270f995036d658201d41d4002014012a0420008630ca1990c0f80038c0db0ea1d40013c7260e04788e6a41403d800,
0x1782f45cbd8777706e0075000a7c0d931582a68731e45962180028b92a0654d2c10d4785958850001d43e882124281a14fd06a0c145a870321d400075060a1c0c81b5160d53d17e0c120a4087b0ea0027ec7a9062640ea8b,
0x712d0aa4d34108692a45338630ca99108e30b046d8e635c0e61b10eb219397558fc9a8fb25850c95927243b5174294a93cb0a00003a87a0b5329c49a40fa1f894887e30e4d1188f11cd4828085b7e2183d94090341e85150,
0x1560038c2231442105201d54629c6b9a44420b53d3422622a8002c10f878c5380014835d665fd35c290002c10f86b8f9dfd148001c4a9a530884f0ac114400145b5801e2878c35744621800482276e4dc809112021ea5357,
0x6ec8a7f58e0ea030052870601403d05a995209c49a40fc4a443f18144b05c98db4463989888535c2191add986f0d8840500010c61910840d0e0430009fa264500500c02185512901ee24420ab1ae7cc3e050000b32fe9ae,
0x870460842f20ea0014581903a1443c06054ca8c060241441d46b9a405a9e81bb5a4f04c02880058229cf19e1e2280164ca28743d89043b0ea0002e83106f3fa408240300b5130d792ab05448e6060b2e419f50a200028831,
0x2043da1d8aa0010de1b43421029c000a703720a4087b0f6000538d73480b53d01814e001608e60ea0303dc810300b565a263eb20c183518de238f0cfa14e00241289048060181ae5960b47c9f50f91e8f0a9a4028025143a,
0x6e1ec3c0600702a80501b542101528d0b1ee3109d908752789023d8770d07502e0002a86b9a405a9e80c0aa000b04550e6154000062a154c1029c038a72eda9dd3da780e0002891446b853d90b1e0b5509f30481f164a00,
0x700d9449ae14e2191a8640000c8182890a20014f29c016140002c150e0c01c00b536a64f0840000a794d12c3c2e243e87e6b02267e86a656ca01b8380000b89600571c9fcd294f0a04b401f181b688c288366453fac7064,
0xfc21c3200c01612d4dcfe3db2541a87b0362aa1d0208772889006400084e514a405e2a800020950288002c15327843d8000c81e0302981447b405019036a854592f06cd499103a1a084d0a43b0c80014f81b58228873051,
0x6ae0dc1d32f50e1c09685d0c8000170590e22a93f86434a0b8000052554d428129712e21ded37a6c2a80027f29e2e0d25880c800c94d897136289607f8653682a80da1f1a40600bb1c05c32000e3036d11850258e39c487d,
0x23c21c60917442b4588004ff2fd4c1a50180282c94fe301446da236433eec706406ca241d0ad15c69110a7a6844ec57000582398d70a7b2163c169f30f8211001020490ed648f615c0023ccfa2762b40028b26ed58418a1,
0xdc14dc60841230c67358db17630370008f2a742c884718244480879cd62c1bd8c681634d24311640001832163d1e81d58b019632c68b10e0cbc18a7b3490c4423880a6a6d1a86e8e10d1de3ba3546ac540b58002a000479,
0x93a0ea1887c210430f9b706dd1e487122216429e919360058cb242316c001c43890fe2d0000ae00a0189538b0dc6967331e104244468306a42c8000a850e0295447a0280c8590707caad93dc703480d5de28b2d9418a23ba,
0x2581c85900005c1843a07916400c94d321694d02c884a662d89538b718244484e6744d00d2d8b06f631a158d142a204b4316a23586b8306431e80500f0c8b52fe9ae05c0013fcbf34a0300500f29ea1c28a8b156c841b0d7,
0x6c2c85b0400e41000000c01612c5900053ca68961e1712b0510872000a76309a4066b05908e60800900c02d5967d4200000802c83880c0e4a7896040000c5d910331700014f29f0362d8004618f40cc1a3220800c42b071,
0x2580667e85d5161f450036686304000b96420f019a780162f44192c5529ec0a8364f4d581d09350ed44968c0000e382e92d0fa24943b420742f40047a9f619056836074a24320000641459100b0780cd3c0b90002e018832,
0x749e8570004fe6978c2230801843a07915c100000400f0180380c00642e5910b80140f0198595429e15301608000190b2f078300000400b01646000a1820c81eb222580f019b8e0ba1f449340726240200006431f01e033,
0x5161b8000bd0ba2082e8008fb1f006040000100028062542a14380a07a1843a079716aa03712f34aef6733471221f9c63890b20f40003d0641581e8000602b8308740f2e2c5431e34a2a00003d0622c947a9e02216190833,
0xfe205ded37516d59479a5a6c03c0753515036c571a4b11626c543186481a5421d2492917e90a0dc002713156818cb19e35c6d8df1c63917684d032195ea2b8002ce59a7d4540006423001e0330e21c02e92c8f810007844,
0x40d73e540a24b77410e9241d442ee8ca4214514aa15c8141b8000b9064c885c03c0661645d92c00ae39a097e12023c3039317200147c7d0162ec0047c180014388704fe3045c80050e0c03705a170e245a03108820d1212c,
0xba2040400097f1e80292a0640c15438b718a1c97891120cf19fba26802801bb51684284570000dc0285c85a170e245a0310641105904b1068909607f102ef69bdcb6acaa4d2d36b994d6e70a81b62b8d2588b1362a18c32,
0x2080d78d28b0c80020acfc1061493d27806e174000d73d2b181e8008f51f0330670c44b002cfc9fa9fc968a09fc0d94581903aab4170000100b81e8032534c8370610e81e45a5340b34cc5700c0141458f3211800f038064,
0x11f405ab60e00f4339a458c7716501482a1763d92d0ce00131a788f60dc96a7a9f806041aca6a27749a4fa0ce0014385125a00c0300b4fe694a7f181b688c2e81805a35d608e65963e47687c14e404811fe8750e18b908,
0xc6e2e06b9d4bfab28d90e102cb3c338000dd4e29ce41403235b510a17000142ddbbb81baf45e7bccac8eeaca15c1b80006e15c3a8d60a20f87590086e000b2c7c9b20f829cff0ae0017f5655eabbc6b2f4ddd0f8bdd0086e,
0xdc0024106e0dc0016704e5b46c85c80062ee241a88325820545b568fa24c9c353170000338050351f53181006aa2c338004fe694a7f181b688c3392c0360660aa8b7220d49687d62e9e81bb2e4f0d003800bc658cf1ae36
]
private def c210_22 : List Nat := [
0xcb9a009c718302514a8de96a089b7f5ee46101c3756477460000402841b636a214300000d73a97f5651b21c2035678bd0001ba9c00da731ff20a018630c88410c604429b590e1450e0d886e000a14370700c6cb99303c,
0xfcd583380005c0c8180640ce00c94d321714d02a059a6606a3da7f25806c0c9a59fce454594f44a200410b917a1b8058c0a714e720a018630c886108604429b590e216c001700015c775f28701811e41b8c0000b28570ae,
0x1fc61118721064b02447b25a04c004fd7224dc4fb566a8e4c4d8720011f4964fd9fce445006e00019c1b47d2593f5c4cfe0fa4a67e7180e41a20aa232762b41bb5a65a27038b930ce0014580fe30a78392232593edc4937,
0x7221f4240008f7c2096cfc72420c4bb560800023e92c032e267f2890fa1f8948859f90541b83a51ca140a82e0000b80600a0a204c0292a0341002a29e25203dc4a8b77a0d8098004fe694338540b21b81883665ea2c09870,
0x88494c1516ca680aac13c8b2c73067000120960568f600c2000062e6901700b51c0dc200666571e67d06a0ce20c9609592ae5c94a9b58c0f4ee2caa704c69cb4f05c001c4cfe0fd254338000904b23d84000610000389,
0x5f6140000481064b23ec7b0164b401a8ee10e48282c606e0f4ee2caa700629cc812644f1a7840000a2c1703116412c200660cee245a4021064b0d25886ac15b13589b150c61908640c423163844b78ad086296518a31382e,
0x2d4729bbd77b2f681e036b04730670300b5659f503c001439ae14e82d04c3a870bec8b067000b181edef3b8b2af753803005054d3950e2af2081e43a4925681e0002d94d067582a254729b1cc6b81b8a70ea82105a09,
0x8628dc9e1c195a1000034913ae30174319b87041700040c4218002e000e245a3bda6f4d80f0004fe694a78a81b688c1703662e692c40340801980f003252e245a12c0ab1f40680b5076380b8170010540f47d0a04b1c481e,
0x5d3f9123bd07ab1ac5d3606f7f6f79dcb194de81deeb1ae304a97d8630d0440876a2706c820b69f2918058ebb64634658fbb9a2eeee8abbf781ee98430b07417000080d2511ac5bdf7b8be82e05c002c5d36b194dec6b8c,
0x6ee4dad1390700014d8710ced59958881120dc1d3936b4d34478400001209629e8f600c1700002e0140312aa6a068555eb0e20783e87e4424a53185682aa785d8110217b145ded0680b86c1a5ac2ef5a4b8c9fc2740b800,
0x700000292aa6aa780f1290a00013f94f0704a407b895164b01b47d08000131c1553ca6b85f183484b0350db446b05c48e60fa1f82055002a0e01b1ae50a29c4303a4173ea1c13946cd69d6551aa40e000356070cac44071,
0x25a691640f63dca602f05c65ca71c783106e24da884f048a74248d040e48a1a81700004c3d05a02e0c8183171700d43e87e516d61a89330a21900601300005c0600a05c1982827f34a53c1c00350e1000b80082a09143838,
0x8f60b8000170cc1a20a8610f298f858b48f4c78d200500c4a8089a5b16a6d47f08b180c41bb8cb1a2c618a3786a0b840ba215a05c004fd15a88c4eac569c7a4ee0f5a72b4a9c02e0000682427f1068909608134b1ee31718,
0x8000143aad582aac0ea8b1566b8f4ad809e0000c81b516b241a4830714e09953969c100002ca5963e41c00005c05c0600b0701983cc7a02e0002412c0ff1ee3e29ce104b43785e718e3c5a088070000019297122d096061,
0x21c1540047a8f8188ee9ee2593f27e92d0fa200500400aa35cd22ca6860581b2ad516064200000aa0640da8b5920d81c34302c0d23f855000a1d56ac103a0594583835c1f0539fe0aa00025b4334813c0c8407181782e2b0,
0x9fa1f45009f0aa1581b3433480d1608128fe398d701614e0e5429fe0750c45210e15b2e4f7012000a2c9b81d6aeab41b8630e415800055348d0d3c0310aa0016084fbca39af08620c778856de335f7903e1fe4030d254042,
0xfa2005034334813c0ca8b06920c1c538a72d389938c0bc171580120000e03e1fe4030d21baf72100e00004001404896824722e484192c12ed61c7836df89ecf41a4582398539fe8630c8861089330e0090008f6a1c964fc,
0x65cd042f09c7180e0000481064b23dc6225a1480b80002f4d02a05a0b20693f9a529e04801929a651ee9992c9f93f4410a013ed09a183706ccb94585e01e03953012001c606da23024030058b28f51f0311dd2593f27e92d,
0x700000b85482a18531cbf1680d40292a0221f43f7086b0e30440170000693f9a529fc61118170b41641c12d722e484192c12ed60291734f617805aa50ba0f4ee81859405c0047b50e4b00c81b9f8a2c3e88006ad0d3d037,
0xbb404c0903206005c0600a0a2020000170064a69902e50f4d02a05a0b34cc0d47b4fe4b00d81934b3f1a1a8b17a53c400a01720e42f05c070cb9d9d50aa354eaa555778ee8b625d02e00152aa63ba034570390001782e2b0,
0x5c2c825a9f0220b80001a94c4149348e024690058108625f55820405c0010b20594465089920e1d0d1bbbf720a0680027f34a53f8c01342d28889a128c2a60d22058639021a017001c6e531c10260010bcaa0240000453a,
0x792100003b977054c1e80016605c955350a74dc2dd3603436009a169448494e811537a041700005c1781c81a06212d94811088a763f86b02cc91419d60748593d4a63484171a01a00006a534a724c0680000b0200e01c800,
0x31e61cc84120ac0020d41c83633c2a80009f2782780051cd689d08b54ce283788871e1480027a9586909290d22b2e5bcc34d916382780053e02d470374f46901a47f64c4f2a0d4307b514bb96a299512843f672e29843888,
0x53578435de28c378cd22c1bca39af22ea5fc4050b43709e00029a981001adc9297a8006c0ca8b06c100f705206e9e8d203464c13c2ea164252882000088870480b7986f638d51abd9015a0e41b0aa55c678d3472f7c2e800,
0xd60f5931772e8ed02900009e1782ecaa0a48586b9a48c2322479ee6f50dce0906b1c380736c85ac4340dc3c9586b0278000620d99485d0012a90b4323824048337986f638730ead90b048681b8792b0d6052000a7c0da87,
0x3ba84a1b8400000b8960054fe694a7f181b637ad40400b613c058b251c0dc291a48c29e84f06b0361794c82e0001742905e070a6c3d8190a40010b2059452d089e4086817400432382405bcc3707839a3fac103a06d45a9d,
0x51cb14bedfdbdf7b8f2ded5617b2f584f00004d0b4a2424a740884b51cb194de413d26ae9ccc1a701000027f34a53f8c0db1bc05c201a409e1490b05d944a61090170010ca1b9010a4000ee8e653ab040d84f001186620c8,
0x380680002ea7405c0292aa6a2cc0d0d802685a51113424102309a402e00031a217114dc2d81aa6c068000631b404c20216227288318002f21006e04f42d2890929d02212d472c5c826ae9ccc1a7018c004a620b8d005810,
0xd90a754590d0d60d82b4aa958418d643c05c00005a8e0760f0d5a7a902c982b41c0aa55cb4903a4a158002169448488c29d53006d02af20ba0000d01c42c176512984240b8004a68644140e00087485a51212240a761d818,
0xe3018c6dc3a05c0000b92d00ce493f9a529fc606d82e1ae69110c610c90e8318c82590dc732cc0360653d28b06e0d9a0b4313805c0021642528832000e37298828630000b82ec3a86414ad4105202398753795836380d819,
0xc804c02a7f34a53f8c0db8756a0170d73483221b8e659806c0ca7a5160dc1b28e6de02d00caa0260021905220a804808e61d4de56081b03215945caa06c0b8004a605c018098b33823706c0da91c13cd20130009fcd294f,
0x242438830339470d41722f452061a7883030001c93934a60b80022f452d380c0004fe694a7f18e3636e1d5a820a40653af89a10ddbd00b1d563b8744ad9163d9301821b64435d928f364cdb85587840c0b80002e16a3d06b
]
private def c210_23 : List Nat := [
0x4030f1c5256030001639a41c49ed6d0100ac0013d035c897637e482402769c63880fa1f84435809e0000c1b709eb1cd20e24f6b680801800036c75049e1d12a3f81609e00320dd620d0d4248004f51e72206b0937637e326,
0x1791147ac5470158004a724243a5144b868419009b71d10d54ea9f9463c03591d05cc9a2aa29e1c83da70984aae3c2b00091c6901ae3451604027800e3670480af89a10dc0a01834a13cdb8564463a857b49c881faec106,
0x21a15960acc1ae04c00019036a2c1aa7a06e6b13c43c01641a55056000dbe191a40920010b4a2230df5bf9210300000b8062542cd438181b88906c0da09e70480af8028158d227b4f402c0828fbfa0ec7804902e00163856,
0x9441d035d3740c4194fb13a6c8ac2300097f6a38c0126f436ec7680a73b22c7e7fa75c7ec8e7e9441182300094a0193f9a529fc621d0db02e000098320600600b8054fe694a7f181b70ead404920a4061bb7a1cc3aac76c8,
0x8c000230da29e0189553509e41480a0094cbe01903050e0520acba53a14e510740d74dd0310653ec4e9b22b08c00027c8e94c6910ccb68f484c27800e3618c829014000c8182f886f4e0230062554d54381482b2e94e853,
0x8c2044d204b51eb182037b3574ea1a05340c1000071fe310d61a0ea09e00059b7d00c0c13fc7a34a1685414f03436c0d00002e1186c56534bc6c31a7f20a4050003206001ab1af850f5900a4ba53b2883a06b20ca7d89a2b,
0x174320630b51e82000008c858324a22304800d11324218e3d05a432a76309a4081594d2a7f00d58c08d640968ae5501a00013c0312a08004425a8f0312a9bd83c1892b48470a0aa63c200000640c00c0630011e82d29d,
0xca193ddbbb829c100002ab5ae842f5300bd2068000130340153f9a529fc606d8408756a02303209241480a0086ede87558ed9043503056530a5c3581300011a1904534884e3d4610b4118001052032921bb79e3f63b64046,
0x70cd680591d49a4e66b046000e48200310960d9c335a4204ea97040000d0c4e09d130d69c7b5606f52af305b13d526f3aa6710856a45e801a4f150a854140f21baf164c6ad1e1aa95806e63654ca794b2881aaa1546a93a8,
0x51e0c01e04d08c0006f4a59508946b0db2590c9668a809cb3ac51c120c805130f8b12e2ac404f0800c143819036a2c5c8400012923d0460d61d0200400000c45904b06ce19ad28b23a4e40ecd65ec42c278006862781ba8e,
0x8fe0389e3927262004fb8ca080e02d09e09a000230310642c82583694c07268a8b20a35cd200e6dab376b2231edb5da06d8db5b6426a1945aa988f20686a11800329a5c16c2d38871422c2680009329ce09010172997c37a,
0x72c25a8222f98d95329e52ca394327bb777053827000682e1c9c91d4212b18903a0ac001470370786ac4f47f01c03545ad7070bc6f50f27108f26b08011406dc7aabbcc842f3de8bd2154c852d84073027800016a381b83c,
0x718138004a409a11d09c7a9c42a11184d00013655106402e28270db446398756c89c443435c3c3583a25601b598b4c7c8568b7686d1da209a0005404e59d1e83584faa01581b83caa31fd9355201a6a97890d8792b00d939,
0x9a0c143819036a2c5c8db4463ab6410d0992fc23ce26261ac0d80009c16900caa0161321e1ac1d11e56c04f0d6774d932659e0f006c77542810260002061317b84c000b622d9b209e0027106b626c981e3416482304e05e,
0x8c4b00d8310642c8258365160380ca8708e13035aad54684d034a29481965d90524a35db6b6e05ab308f01535f0d66b0f602a0023d05a1513891184c000692c4432b1362823800093628e0d5a203626adc376f5622c7343,
0x77b8cda0e3203600024b6f94e3706c0da349368058105b30c619d370b6a2c780ecd7c81a9b034d7e0e55847fd8081006ec1d85b0c0ca1d8f41ad9303d2d4fd5fc94303200251113982bdc7411787e0640027f34a53c205a8,
0x80e31c5891120d000e000a6e81a9b36908000016a1d4211e83583451606d9480e7111c0eaaad778edd3526b29702016800366112fec7f01c0d0004a23ac44c06c378fe1100db88718751c5891260d0016800a6e16e9b329,
0x36112fdc7f27c5389d50a036001c64702755d1de3b78feab6b9a6416a110a2bf351657c1a0003ad3529c00d2600d23f81b370e31c5a4c1374ea1ad39b1ad16c658b05a0002381c9a2db46b0d7c6f8db1a82d4331e909866,
0x4483600da198f484c3302d34936a18a06032001a0840718e2c4802d00006e99cdaa694ddc553605a26847b4968a20819b928fe4e80d8006b4d6c4f82d000db5a0e37ae15d719636ae35cb1ae3305a8748f47a0d6c901a05b,
0x2028057c64101a0f23f82d000dbc9092621d2898236923a0ddb701c000a3c05ca72432880dd37a6cef457b416862084e392036001c44700b4805b6a10648ef035869650ee8bd01b0012988292524c064188b20975bc0e0dc,
0x68000d258808e0d6c48d851762a1881021d29c168000360b69bd3677a2bda188213ae480d80071016816b6f0384849310eaa004638369aa26941bd52862dba3cbbc22a1acb62f8868edc069d416ee2e84b0e1240b4001c1,
0x36e0540036f0384848721a016045b4c8206e0700028f0160465392124c4390d4a29040d080a015f0e29c4313a714dc2d86ba6caca713bd678d0446933134d15c6d39a740d000369080db4d2b887184742a1bf71688c48340,
0x72427448b430622c825b416287597f05713422e3fb880885142f28b6b0550ae18d7bc7280c80002a014955351660641903050e0b40d834038704808845f0e29c4014a6e1869b09e15ecf01da2311b905bd34524295a674cd,
0x11019a666f0694844310380000c6419540cc0dcad8fe8640d80001c037852f731e6108441c84fbd0ad81b000c5a710811040650c81b0622c825b413acbf82b9301172b5c41452a8571ef3dc38406400018c820e80d800,
0x9c4d05c786bbccab6f380dbd0a140ad50aa3549d408e0325a8bb974792054003b77705380c800556068f481500004c01929a655640aa160c818e514a88f444c90918240169c5019349622c4d8a03612c2b81c95b1fd0c813,
0x4207a5c43875a6200450db71eb5ef35eabcf7a2f485531e642094228403140d8009452a89081a0000540180637a694a7f1887436c0a80094b2a0960054fe694a7c3a44a3586db92865c6166a0125203dc53435162744e098,
0x12eca78ab1af274291061d50d40e0004f63224680586841a5dc351d406c0036f94e70500901258015bca7f0746958b09e29e1ae1baad3540756628b1aeb0494b4371406ea8056aa35480c96aa0a970a1bc203200155838,
0x11e22d083888ea16c3086671a2784c83a69a06c0001a95000c031bd34a53f8c43a1b606400015034064018241909e81d37a6f24980a8000324849310e6ec6940d92901ea2c0e12aa6b4da9bb884030c46b0d7bfab50d7019,
0x740700027b1900153f9a529fc621b8e6598b046b81b00006c5981700605c0012c00a9fcd294f8748946b0db865c6100929714d0c0e03a06ea15ad3860364c045a1069ae218a0990b6199c681b000c584f074038001ad386,
0x1f0b1d6a0f90380013f9a529fc61608521cc06c0001794a0153f9a529e11e1d7181b60640000300c9fcd2f1829e36e1d0170000540c81703600c07a8b038dbc9092621cdd8d2c311ac35efead435c054001c1402405bc81c,
0xe30b521b8e60320000bca500a9fcd283629ea2e1d00f1b7c600b800512054d25880320680e81b0380180a80008f6246c14fb1401618ca721c0740001b00b29c9092621cddad81a520c4061ab798683a4751aa58712d62011,
0x63e06c0001934806c0280651ea1c0881c8658d06c01900070480b876f20e819c8102c7597c91d24328c0e0001909e00c80637a06cd28d729fc61664371cc0640028703201408c8e4f47041d3790320013f81b34a3586b94f
]
private def c210_24 : List Nat := [
0x489fd7947934a42c84037e3096c6dc3b870384d72c10060000a83102e0640180f50ea2c1b0444fe015478110360706bc9d382404cdb7921c0e97cc8101a054005fd3666b96b01c001288eb11301b2063f83a6e2de503219,
0x50ae3c1985b0dec7c0b800090a78f9015000c150829b538a64358130009e808b054f0b1818defbdd7b6f65eb00e80630a995381ac040008fd5800380000e0203b0770260300505102a858324a22304802149a2432a001806,
0x274d54040008f11f8f9066618aa835dbd53ce3adf5c5b5571ad5dc7b91726e501902205963afd1d68321bca32200640030558da3c8eec9d1d0df46a3f7c8f88ca81900001d008130220543b0778f3208359f255ae480b136,
0x26933521a4f6e939021861516e3c998170000200600b02134182ac65163dc8e84307f0f1bf0f41d37f61b9b221f290040005903e26800a0a2a1ede03f082a2c045a902e0c40ca01026054088760ef1e54f86b3e4ab5c9136,
0x94890dbf37c086a2c99b556b092c0b80000e8040f3880ec16dc509603206c07133952e3c218616b13912b24f99a0640028b5b46c80d800948d1921a4f6fd3902183c0c21799481900012d8280723a42d0081e7101d82db8a,
0x4149415538bb1e16ec73200680021b824048000859097020b4004356e46b4120005fa90c0ea0103c1d98b20c42ae5c0e8008f08310aaae03a00003a0103d3903b21562c0640028767802846cd01f03de6881702206418832,
0x8e2bc0b80c016042683055163dc8e84307f0f1bf33c487290d95fd5ae3d00400002e0c01f84151603c074d09492a47c4d149e0641881da81506a102d04964120034402079c405f0b6c590aa0a72ee34998170011e23f215,
0x1040640381706405c0021672298dc708d1220642cb8c0c0185c98ca2629e820b3c6a21f80c8000a11843a0190011e23f0070e8198188ca4f00453d04150e02a6271571c4bc9835002e0021d2251ac3646dc3238241804129,
0x1b23e21acd72ce42ce0aef06800004932097281630e51ea28a1aa2521042cb09c10684dda534b4805142a9842bd4941a0006aad612583400128dc1811210dd88c9c103a0014380a25e12c04930952d40dc225144064000af,
0xcf39e33be75ce80e0ae1542bf0301c0007c1078c4838000140240610e81e58f0370002b25b0db06c0023c47e00e1d0330310643281a38e717c550286b6ecab8e08145da0d00001907e1054581d2300d254afd3700280a0a2,
0x25f209a39b44b12d5a5550260c2c1c0000704201690b0748947c3914a07c097c8268e6d25ac3faa00589830b9aed2850b9345f3c744e88d0fa1b4268383d074cd0380000821c0f1074001b9431ace82871d6871cc6897e7a,
0xe12080881458c328ee0f55a02887c0380005e0b5507092001752fd0124661881102d209429d9066c7c2300021042c1d2e944a025c885401200143b7e01410c19c7a516a16b30145de0e08e03a44a365c8c314a07c01690b,
0x3d80240021563c81ced4310320001c031012028258115de119128d91f03adc8c315a01512802d0320fc048000400e8dc108238ddc230005d4bf404c311b20801d1b8238ddc0480007010423540015506a1049770ee45e3b7,
0xc4e0e00038ea1806431038b43546d1552b46ef1dbc3f2d852ca38e77f40640037c6488401c0009cc76641019aa3549de16c30341de197c032001be2104973d40c80006e16ad52010b36ae198362300240caef2c2045632b6,
0xc5447314e280321512812f26011ad0da2b470fccf8e72b8550afc0c032001be350420209aa626c4e0e0a426776c118005127749941c000722209a481925e4c01c5a1b4568e1f99f1ce570aa15f8180640037c6a884313329,
0x98001630f53d82895a9f208c00016b7c8628406cb2807483c168000a016ad5059b560648402d2160e9128f81d6e45281f025f209a39b496b5400b130aa3549d9a589ae67c7895c2a857e0601900046618d501b23947183a,
0x7acf205801500005cd25a95900d10b0090640c028835014a2c0ca0103c0543e87e074d611b0090010cc1b1186fc0cd428145de0650a82d08d542a8d52098e44f94150c20e9c747041e4c01c0190008944103a9cc420ed431,
0x6780b400019e2a85a3c47e00e19835832194621864a401a814e0ca96d210c12819000e269a53315e209c8a500a8234488ca6780341f8410932a40cafd230459c18190015000a541a84ee40a8079041643038c032000c116d,
0x711f80ca160100003a0798f0ad1080380000d10b20d64e0d8000190688415b0aa0b40d00047864e199542a70d40d00047e56a8400c8000124a69901905a85a3c47e0e802400389a694cc578827221d03c8614a0c7846830,
0x6f0999b8cb786f59086dc820759764dc987972873838825044ad036000570aa41b7b63341c000035905bf810066a2d930354191e81b0008fcfec0480095002092123012030058b2020a2c2183f6fd27143918600c080a036,
0xb22bda4db53494cee3532b8e0d81859607e105a528b4a82840835703475a6a13709605a3f833370999b8b7896f0dc86dc82077261e5ca1ceb56cb838b305141c00050e0281b03216412da51d69a80592a0a18fe10c199b8,
0x7ea2c080500b48023d00f2c2bb88c046000a1c050460642ca3d0500b41180001ac82dfc0858e2310dc1d538b1f4e6c8d3aa77649c753cb274f60e3b62ae56ca0146a2a118002f85ee45c1d0007221211287d1054d2e285a,
0x6412e9c01402d1fc21a8b06c9988c212a72dce3d53a40a168298360000d82d29f25211dc40af67816c4113371e0d80047a0d61303e88215ed26da9a408ea7c1b5c5b8f7181b0009dce4899b556b026c2600007084c23030,
0x66de01d0002a865691836000a1c05036426134590106fe0614583a0860515905b0d2c700c000034758190148f41694f929710819b991808e2bd9e24309a0001b0b2020dfc0c28b07410c0a3268e61ad59036000068eb031,
0x8ee028078424f0460d243758c7702686b55a1382db8c7164c82780009c209c938f26c138003496942849bb9009c0019585b9cce31c589109a000088168f32043206b55b65ecc03628a0e8238af104939c903a000bb93d103,
0x162c8083ff5baa2c3803551cd28da0a114140c0c80059126408814032b75758e51d044d680a71e4060004a2226484048460ec1dc0c030b2c0fc20a8b020068eb03109e84e3cb2b09a0440a0690a812d4d00f0120001d04b,
0x27a9868305f0001582901453e80577045242174001012261142b0005f0be493052000a2c21b268e61ad5901102812d582854205f58304724a498e0b705f20ecac846000e44242251054d1008af6934ccd253286448e19818,
0x162c8083ff4205f58312908e494931c115ecf1b5a4322e5582f80008c1749484701c2bd9e47f10488c46933086e49ac38f13616c34b55620e2c1883c402a16190141ac7524143722645666b69368b76a8470aa3549dbd13,
0xd000034036b2e176cc04701c2be3f8827241a88992149c148a28149041a000022948db8e086a000ab40706553448500aee0d00003586965619c00045948704328007221204120115f0c8d2062000a1c0501942c1d83b85f,
0xdc00032845064800038500ba1d8340000a2a1c3284108e1a82f8008fc17c1859607e105458100d048d0b39109020a9a20115ed25a51a4a662869935703a4dc90918032ba80c8000c41d83b8670d002807a9a402bb822921,
0xd04a4238af10488c370720640c19e08d4a01d83aa0608070480a0020cbe26838a630050db81b99a4cd2b2456b0dd021868000e21c58540ea0025206a382864208408f4cf03308d7161c800007065290e0a190813a273a58,
0x1f182c21b8dc18d60ede0d4adb256ed0c80d0012e05d000bb82ea000ec1402e8008f41683c21d3ec142680f23eb7f43d0140bb1e494847082e2057b3c40c16c469336e4e369cd3a0f000143ad40827918b29a08e1e80005f
]
private def c210_25 : List Nat := [
0x536168108000ca1141aa00538c4e3086b0d00023c32742619835865068084108000d044c90a1386e14a68c78a701e0190300a20502e929ab211c57b3c10423521a500eadac3b2060b670500106ab4aca68313714dd2ad933,
0x94886417c7a028198650210001454383f0820740e8000ba02c5901051610c1fa870424a423b3c15e23511a500ea1820b2060b606d09b0a564e4c9a01b000da4391c12028017c4d0630050db81b036000be8214201a109be5,
0x42c1cc37483086094128000a09429a12fa66cf02e8000a2a1c1f8410d528dc19a402242025b0900e8581a0000162c80828b0860fe4e2875fec080a03442d1e19386b05e0000b9a403a0841900742c1418785402832810800,
0x938dd10302506adad88a0000e0023d05a43a2aa568550e3c298e05338a094000500b48042a47a1940c818051028dad879a4042000178212534c81a0250640c003a160a01742a2a900e002522198f41986501401b28c2085d,
0x1104cc4db9602e00057b1010416e7738f2660240000903201c0600a50e0fc20a8b01e06d0002124605cd201d242460b0807000bb8229210420002829a0d819c0d8000364909180722648509f152311e0108b2020a2c2183f,
0x283588710d6e1334da2ddaa1432a8d52778ede898a34c34180b800042158329c120c8061b8529a18800a61f53b87435b2601269019ac8c387b9639b794643417017c37869a287e4ace280b8000a61782d9da86a8a5c6b45,
0x128d500e80050e0fc20a8b0ceab407016096aacbe81a42006c00062070064004a20be1883b07702e0c0208650d411c0b80008c05c9480e08ecf23f8af11a4cc21882446d61c938f136170378696aae201883c402a1619369,
0x620bd1402e68a6dd2b4ac012001c5393720220178004508b9a302e000e21c607d0fc221ac0250000681883209605a3f8435160940ed9608213c0e8000d61a63d3280b417988a9d08e0940004c6482082f349694e327289b,
0x4030c8d21d415ee2c488090001782d9da388ca418cac23a4360ed2130a0b8000460124a4070478fe2bd9e04310490c99b926b0e3c4d85c6aae2018a016d6024000213828066829d0d67b99300908669019ac704a1782db24,
0x42abf9752010360003a0790c31e27331e1040c02881962205c1a87704a05c000590a8e31c5891032001c4b110fc0d5ac3475164cc0b8008fc05c8992186e14a688190ec1dc0d81403a026cb03f0820dacbd9883e0b9c6025,
0x1c06c2e06f04ac78320210ac8065101a3ac4841884f0360019584e0c80240d8007221211287d104168168afa646900d80a012075009238660600c00094444c9083803a00028a876940fc2089f4a8a2dab9370131ea52118,
0x67f88711623c498940c2016d0dac87017001289bf921030001c884810416857b1f06a05c000178fc0603b077036028048630c885a3d01a3ac168378310960500b29d8fe4a421b88652178048000a2a1ecb03f082a2c33aad,
0x948d15a325800e002514d24243721d00600000cd382b18e0140312aa6b58dde80800e024060b2020a2c2183f50e05c3a0790c31e27347a0320d5888030011f9ff8390e2e318e47f27805e3986b9cc209c788871016a3d035,
0xd0da083103a0000301868669e1d123e2a06c2503004cd119e13403000003ca402241d2c28e6dcd181d81b0000c80b8180000c425b4102269c03c3a02e001d4ce70b6acdc79330120003f0889cee3c2d80800009b8a83e,
0x90720655cad43c01c000229460d4003444ac0cc1a0140a5c540d81b0012b251921068000809136dc0cc004a20347590924e24212c0a01606c51641c819572b50f02e000c6d9e05b566e3c9982b0012a9bd80b51cb74d5825,
0x58e0240006d24edba4683e252d140e89b012002514d200c939130dc876d147a03e5bb1e4088080011e03986b724ab04889d0140200489b030074d382b0616582083fb2ea2ecc01005c95c0d84b02201d3d03601c0d490945,
0x5a9238f120155b18409a9a09c0590a85c5f2e2d0500900129836a1d22e472474a72520380bafd90626ca2b452a857cd6c0e8186440b800013291bb00c014b50f10ec1dcab61c5fd09c4240705b94ebb818a014f0e2008a21,
0x8f21681f3113288140980094c4164736d2538dc0ee36c6426f1ab45c660fa9cc799034e835844716ab5dba8b0b652ddd0090000210b43a1b869c048326864a44427b71e040f2dfd01000004a4e8763c21c5fd02005c0500f,
0xa1804c049a786e05c3f12968a9e81f01300005c0c03e082d15a333c142251c53900b416e41b8b088751bc4323fe05c00481088a2c0c33c26690ca29542be571ee8180016581d018000bf956a430d6cf23c84102e0010947a,
0x94c69e1b8250260023d3160b40b80010524adc015800954be818d38026028212430300442b81755a0f83586968ce3d591370260013c12901e0359e28b55a070358691b8abd6e9e90300013d47901a1ad56817000a3808857,
0x3b4e2c0d80002e045832ab4200d80003504404419b6e20e8065237662c0300510e0d6be555aad42003664b855340c4f64a79a269c12800944938899210260c81837f486cfda387e0260000980c0162c94737b0760ac17064,
0x4f40264092934f344dc024838570ac1457c690c0480030c686928240000ac0d80c014be65381734e0461bcd15ba39474ec986a4340d80005d2997c06b34f4e01b0144f44a406cad086a2c084d10360d24134521b4e41253a,
0x6d72041e201710c482f01b000c196e91e23bb2419c370360002880b020c19082ab5601a40c00024c0ac0b80004a938899210360c4592f9a70024050170220613c5be48603407aad5176f4225bc9360240004b02205a86017,
0x6005c0c00c014144048000300901291d21ac19b480b24206c0c0006e0db89082500080480b165f01ac0a3104f416c9480d71ed0d9e48126610d4582400129cd3cd10360453d4799592089486b22ad119e2f84ac91406b45,
0xa831f2a103f092999dcd39a774f29ebb514a2fde0bd57ac2f80400072201c3b0777242444e8080268580483e094d15a32260fc26c50a5803ae28d38414030c99e09471e16ceab8bbfa7500843704244c07ca400e00004832,
0x10e86e1a701204c0c0328fa1d030b11032060000378f81600c0008f007c3a01300002c08305bfa4787843b012002514d244c3721d1202310ed7e0f4a800296e80b0229e894d3203c940168580a824446a40552cf29c030,
0xb01502ca01032aa1c736e0c0244469187264c447a7a9044a406831682cf240afd0935000ad41773508068000e8185888190360023c5600261d03304b552e38088161222353d4a39564a48c33c5fa126a0015a82ee6a1013,
0x300013d2780220540001824848e1d80d0162c80828bb7e04c0dcca56c1c10831860132c2a201032420749d871cdba1a24001a0023c0740cd32991b8e5514e29cd3ba794f5dabb614a2fc5d3ca769706e001300004c0d850,
0x1a00006d60026042dfa8b01a0001904b06a044068000100340600a0a20dc2a38e1222340c01b0b2065548607264c447a7a9044a407831678d054583f0100023c5600e80c5548152534c807b3c5160fc0e02a1b80816e8f4,
0xa016190841678d1c3f00d0000200681b0301510005903204dc70400c003048a13726aa63c931010000280aa1641c18c0180001602a2000b20655438e08018048a137271e4988130011e03a21301a030050500a28001136e,
0x9038d8226355178cddbbba29604c0021306a0340000807c1280681b0261402c054642e382088d678d1c3f0080002c80828b0261602a32171c1042189111ad2009800712c5c3f04168ed14468130011e03a066646e385908d,
0x874b750b1e99a40740027b252d0d9e09d268e4c0e8000c801a1d30540269c8ec8e024db894a4f68606000478ac01d0330730d60c4192aa55cc31470150280589480d00c09a1d0dc34ed06536322601b43ad0c6da1802de37
]
private def c210_26 : List Nat := [
0x904c600d0170228050b30604a4740b80003a0c41904b02a0b80886400d0e86e1a794c1b493b6d23d0ec78438bfa4708b80e5fb204dc1459ac550af8ee81d100ce8e08490306600e00120a653180220623d2b40601440e9a7,
0x4864299e0d70380680043a42d2897e1180300006e2d4bfa3b00b800904c61448110a80642d80e0348002021642648426ca707e0380001809a0fd3d81225203da1aaf49f2890b21060a0380000e02e0c82582e01a04406800,
0x8f01d0330730d732991b272ec08c1e31f90616c1e9772e8ed00700002606c3b07701a0282880e0620549480f5161100b8180348580e0194010c8200d72437f6689b301a0018b3884268182019b03800251213242c597f200,
0x53e4a40721287469da089a11ed140700094841db4b6c4093852588f68a0380000d01802c590105160380d876994c600c80940c800202138f40c1b4243678d1c3f00d00004d0b43a1b8024048009a40186e3e55ba7a409800,
0x272900500f02e0480012720e4712d369870d18858ec11a4c5b6ad4679334da5968a365ecc01300128a692261b8d161d091480e31b8a050200023c5600e81983986b00c0c555319618ab8118600b60500b0cb08920c2c02f,
0x8f01d03306b426c658604094841c09800944fecca21340c065888120000380d8760ee0410b43a1b869c090310260280bad401e78a4729a402038004a650612c83c8e6da4a5a0930496d140980050a0493d92968627527b93,
0x1405c2da0602c84c899216e405483a1d062bb99692901e8415936d0221064c33c486028000190a6c44330170008182037620e0580028994e1040a80002884c89c7a0b087588b7240c050004a420e8742047a6341980a000,
0x20089452fb0d4c2c3d310066a01482c37a9fc0292aa6aef45788244601c0400d07c1280500c0162c8070060240500080000c0250b21d875298d38060011e03a066646038000060211e03b806000038090130ec1dd0b014,
0x373ee8dd3bab75eecddbbbabb577af15e6bd57baf95f40202705068ebf585
]
private def c210 : List Nat := c210_0 ++ c210_1 ++ c210_2 ++ c210_3 ++ c210_4 ++ c210_5 ++ c210_6 ++ c210_7 ++ c210_8 ++ c210_9 ++ c210_10 ++ c210_11 ++ c210_12 ++ c210_13 ++ c210_14 ++ c210_15 ++ c210_16 ++ c210_17 ++ c210_18 ++ c210_19 ++ c210_20 ++ c210_21 ++ c210_22 ++ c210_23 ++ c210_24 ++ c210_25 ++ c210_26

set_option maxRecDepth 2000000 in
private theorem checked210 : checkColumn 8 59186376 210 11 11 2047 63 3342 80 leftAuts rightAuts specs 0x80208120a3b6000001000000526000000004810106000406400025df300ffff5ffd75dff00fff7373ff7d7700fffd73ddf5b7f00fff7bfbdf5a2b00fbfffffffff00000a00a014ee7ff2d0304053f9000121902371ff000000000000000c96590fa2f0ef00001f9013d1bd00000000004c48ffffffffffffff000fffffffffff000fffffffffff000fffffffffe6000fffffffff66000fffeefff7df000ffffffff69c000fdfffafb6bf000118191a80798080dffcdff5fde7980e00082c6200007f7fdf5931f7bff80bfccfffdf9a71800180516d763ce80e000eece600007ffa0c52fb79e7180fd4404a969c798042a0ec2c710798062244429f1a798060006ece600007ffffdfffffffe00e4ff7bc70e95ff44ba008ded8a0051ded3afdba600ecff7bc70e95fffffdfffffffe00e4ff7bc70e95ffe4ff7bc70e95ff 0x3fc00000000000000000000000000000000000000c51200003144800000000000000000000015120000000000a8ac5120000354480000c5120000314480a8ac5120000000000000d5120362b5448000015120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c5520000001480000c5520000355480000c5520000315480000c5120000000000000000000000000000000000000000000000000000000000000000c51200000000000000000000000000000000000000001480000000000003144800000000000000000000000520000000000000c5120000354480000005200000000000000000000000000000000520000000000000000000000000000000000000000000000000520000000000a8ad5520322b544800001512000035448000000000000001480000000000000000000000052000005548000000520000055480000c5520000315480000c55200000000000001512000005448000015120000354486d8ac5520000314480000000000000000000000052000000148000000520000001480000005218e291548000000000000000000000d5520000001480000d5520000355480000005200000014800000052f962914480000c552000000148000000520000001480000005200629154800000052000000000000015520000355480000d5520000355480000005200000014800000052 c210 = true := by decide +kernel

private theorem glue210 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (210 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 210 11 11 2047 63 3342 80 leftAuts rightAuts specs 0x80208120a3b6000001000000526000000004810106000406400025df300ffff5ffd75dff00fff7373ff7d7700fffd73ddf5b7f00fff7bfbdf5a2b00fbfffffffff00000a00a014ee7ff2d0304053f9000121902371ff000000000000000c96590fa2f0ef00001f9013d1bd00000000004c48ffffffffffffff000fffffffffff000fffffffffff000fffffffffe6000fffffffff66000fffeefff7df000ffffffff69c000fdfffafb6bf000118191a80798080dffcdff5fde7980e00082c6200007f7fdf5931f7bff80bfccfffdf9a71800180516d763ce80e000eece600007ffa0c52fb79e7180fd4404a969c798042a0ec2c710798062244429f1a798060006ece600007ffffdfffffffe00e4ff7bc70e95ff44ba008ded8a0051ded3afdba600ecff7bc70e95fffffdfffffffe00e4ff7bc70e95ffe4ff7bc70e95ff 0x3fc00000000000000000000000000000000000000c51200003144800000000000000000000015120000000000a8ac5120000354480000c5120000314480a8ac5120000000000000d5120362b5448000015120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c5520000001480000c5520000355480000c5520000315480000c5120000000000000000000000000000000000000000000000000000000000000000c51200000000000000000000000000000000000000001480000000000003144800000000000000000000000520000000000000c5120000354480000005200000000000000000000000000000000520000000000000000000000000000000000000000000000000520000000000a8ad5520322b544800001512000035448000000000000001480000000000000000000000052000005548000000520000055480000c5520000315480000c55200000000000001512000005448000015120000354486d8ac5520000314480000000000000000000000052000000148000000520000001480000005218e291548000000000000000000000d5520000001480000d5520000355480000005200000014800000052f962914480000c552000000148000000520000001480000005200629154800000052000000000000015520000355480000d5520000355480000005200000014800000052 c210 autL_ok autG_ok specs_ok checked210 r hm hw

private def c204 : List Nat := [
0x8eae29a9474716d4daa4736aae3195b3471ad0da396071a0002a04c381254002ee49493036aef49a47e4a0005267bc6ea930001542b2444acfdc533f665cf0c003c36c8f09b2a256ccf080002204661a498002264995b492,
0x398e9424226716000a386365c731d88337607c5d73ad8e80003c0793ec7cd39a7023ee300041d0aa159e1c1c4ac32c668a852eb012a0790faa59542aa27e23c4c240786001d78de852fb5d74287deeb5f819359045dd7800,
0xc68a5e180083a1560e2ec488139fe1c67f60cd9a1f80e2e2c0032b7f6ff1d7bc3380e323a2ec7162992b06a0de128d2a541c029d132550c4f0c002704dc1f1d3ba67167bc420854e229d2a04a09289cd206071600019ba4,
0x3f09e08ec74000701fe3fb6681d5c5c2a3880dce184e49a928e391f716000298693490a8002ec09c70d24837845078e242183e14d139a40d4e2c0042a7d8f0dfb3f7716700283fc388fec2183766870c3887509c7fd76096,
0xf221d073470010a46f07a0f70ad03c2c08c64da38006681c43aa3753e5163980049471c534288590ae14a2c8e8e2836baf366bb91280f08c1006e87810e220c4a0c0671d00024d39447dc50000be1a529baf000cd038875,
0xf2a45170901328a5541458ea001a39c58590ac6f22c44a21c440dd0f0a34c1a88080471060de0010a46f07a0f70a1240aa8ea89d010740ea489480de0003743c1a70da8b8438885111d40003306e4692442868e8b112878,
0x7eee2e0ec1c8e6ff1fdb340e21d4fc29f0663315c0a78e8515761c609ce2c0022a0b6161251c74c24723a000488165229c214eb01fabf48e816e398de75e18129bf127efca3aaa60ec1f5170995244890120706f1cc00078,
0xc4174d99a24c29988134300029c542b82989552b84b1bc0003c38c4e41fe398003810742cc1c48a70853ac08e6d1d802933061e4231f031210c0618a526001d7c730f31d5170888e6000f7a9606e4fce52530c11cc003f6,
0x52637960497933268f7a2506e1e8f84990001e64c29729b268003af9307bd4b0332584fce72530c9264000780f2e313907b11a8c114848930001efc737bd258321cc0667c83f88344a8b1a1c970006912984992c0003605e,
0x716cadfdbfc932bb1224961ba1e03c9f60860dce998a0b61a83780c34af0c004963dea581bc543e01e83ea2555515c4b4564df1564b0007bef7a4b0a71509583506f4aa694310e044d2580025492c1283022744a2024b000,
0x686e99d3a6f0fe20d1634300029c542b84ae531f7000590379600a67dc949f691c5307c4639185369bc418c70007bd4b3a40de1e83eaaa12c26137a7274e1f1d33a544a89d1306792c000f829725c1bc00029228e35ff3c3,
0x9611c349cc7dd264c383a716e906f3437d851c63c990007c8f887f7160007000a34468c260df461264003a4068d0ca38de74e2a5d325274a29913b2e1003780026f0fe20d371f414c471290de000d0d12a27100d0c003a5,
0x29a8ba3a888934001fbbf6656fedfe49a4a92586e8780f2cc0f8129083260ca1d10be02c251a94a8001efbde5c012c23a5639829854254092689af35f6c2d891508010a9c12a0009321e1981298e726a4d00092cf7def2e0,
0xe2688fe06c1028be4b80018e8a4390d910e8c0d122e0e01c00008b1127f06380014e2a13ea7c106d0c000740ea7f06f0004981383505238c9261141e84307d132270ef2640032b7f6ff1221c083a1660e24592c29c3ca97,
0x932139fdae0492718fc85b83d0883ac2144f07e4e8007bef79701c07f8fee4c8640d2710208de0e125c3524d52726e4e27c50e25856b3492e000530b8494b20a3c9c0002504d1fd936001148721b28c0d1495526001150d9,
0x45e8a84c9455512780049e7f61e03cbfc3801642aa4538429c2318701e36d030710eb1d42d85864a6c06d4750008bd1508828b1d55494d8ea000fc8710ea22c4529f28a8a9148690da1a1702280b61cd94c9e000911263fc,
0x8ea631fe3fb3f21c43aa9f1985155c22a14f2702a85b0b09291426114c1cc5528792e0017042a0d48a5268969389f24e0003801642a9c208c100c380a01e36d032020e21d41a0383183690bc9e0b66cd252e70dae28c6000,
0x22c37949ac9936315528960fea3a4e00024f2719a075938000c32e0082190ca2931b47f0fe896318000938436687fc3888312c8a5170659380004f09f7c03ee0dab7184438940be18124dfcbc330c45c12bfe4a926a4bc9d,
0x6e10d010dd314610062c90001d46e077504a0c3e92240e0dc21a02314374c600030c1002318701e36d030710eaa003987d42e26517a2e0b61b4d980f000f7def2436a70a9a91c448eff859bfc7f7270c32e03184a820864,
0xe2a003987d0eca0459aac80a3763ac0768f019a38003061002319440e02c2198a8ea0019d24a0b68bd152271321913386d5588c1560001722b93fb3a000af462aac27cb199d14f16ead53293f5580014107d0eca0c91207,
0x15eeb1d5c75558618950253f0ea1d4a2a452259528c527ab217014b29600093b8d3f0ea1d4a2a452258ffaa50864f4e22ac0001a43306d4cf1d4003557f6d1dfeb527f8d51a38007fcff0e00590aa914e10b101e0a4c62c9,
0x8e8a52788610e23458a8f938001361ef2364f40002968e7c03eaac5042615600006e10cf78dd3066282080b328d1c000791be1e9361ef74ee901b83374ce94c722544e028330550ce699560007ecfde4e3474ec1c43aa75,
0x4a19034bfe346ff0051cc49e61c5783a4dce2c8c2c8000ab0c30257fcff24e0790f41f5361ef504e9dd2096130e99d2a9c44a89c3e06744cab00026d3e02ce3a93d0f0a724e05945c21c4ca804522c4322559380018ba50,
0x296cadfdaac7bef796418c24ee35ff3fc4869402386945273127c2784709a1218c000619700250c81a5ff2297f873127c2784709a1218c0001e46f87a0fab2093b8d7fcff121a5008e7312783315e7c947096590000c32e0,
0xb80015285009e1ace324684507a10c1f44a89c49aa50007112384116726c6f2ac0c0bb08b2bd494315f83ec54afbdf689651ca94001c648c46d5600005249d7633409c1d4e32468440de0f42138907c29a273481a964000,
0x1ba8a8f90801069c52800030cb8012bfe7f87042384b39893e138af16308e1342445420042a7153820c628007ecfdd21b536a4ff9fe3fb590619702a50b81402786b38c91a1141e84307d12a27100170001c448ea4d5605c,
0xaecc14e9d322c48c999944ae02c588ae35299163ac527cb1c000790fa9f8f7a8274ee904c09674ca71d287c44e898268c5000f7def05c656fec6282924ebb1c6bfe7f870528047096180e624f84e0cc578b184709971c24,
0x6a4d54003537f8d49ff353000cadfdb4730c09563bfe62eb81fe0c508e12ce9a6d3e093c9184127a2c4e88dd4ae124d005e68e0001492768ee34f83fe18aff0e0b470004a812bfe7f870462a6d3e01049e9d11ba1e025049,
0x216ffda8c9292ead85f0bf7c44315bbe19262887e915140fe4c625068efd9fbb554ec1d438a7515e2c5d62b8756a9412b8d30c49d528003827e1d43a94544f1641865c0a9435a3d54a0009e0564964f0003557f6d4daa1c1,
0x44892ab62c8001aaadd89f138b189c898d1a2592959abb0ad04e5f6be9230d72e0b386534a52a5917d0006562f05eb4622c2857604e48c2b9358831089a94e0a2180b0cb1800660d18b1b4600044892b2b6aa000018fa,
0x688cb0b24686b2e8dd13586aed5a35469694b74b1afa1fc43da334a0003f48731a68a589a50009260140310c808dbda232c806dc600370802590b82fa5ba58cb800022a4a18d3452c45c00041a7b3065ed4187b8ad9ee963,
0x9cfed9a24938c1d60f42244f0860fb4a000e18beada09d264e19a406e14ce2499000094892e148814c271c43860b5c30000540a0c338700008dc334d6fee05c3b4e706e21a7b896a0d287d913926e240017004c49a35ba1,
0x12cf94001c05b89120089c8009315f05b0b41809499e3843700883b44e8bcc988c10e0f506a0e3f01f64c80013c27c7d913498e1e4c85b6947042705249271a0f42284307d132270eed2800025224495fe986488ff08a127,
0x83e8957507f1001a920388000ad85e2be22c285f2a493870785742284307dc42ee0a67112391b710000292260ee89c3525d1749f13e8837100009c3e309c13d5c9ca5dc91df283d0a82b08dbe4322385040730ec9e93ca30,
0x7ca001c41f90e27e01dba8302048bfc112e02704ea4c09c14924be5146a054008b0ec8ecb80004eaeb1d5ba97ca138279b538891d1ec1024225a07a7a2e0001249c3230f94003881389302724938707851c2248f08428053,
0x5680dc1987a11a8124c80044e718460870f20dc19a0e932000151152500a1c380500c43202164807264b1970803000fc8750e27e01c83b750644c0811024f95261b51381613aa2a758ea5d59700001382d85a44e8bcd48e8,
0x665f06ca040f21f513a82131264001c1048094891252c8725220be17ef888605b0b43f4503e130c67922bdf24e02c060dc16267117bf1276b01dabf37e4ed1d9bb232865417c994729d4482390012643019d02e3ccc1a11,
0x2269c0005b09c148e33886bad71adb5a3526a0064110009302724938ce220f42283f085248004987248b24c00016c2922744c1ddc400074058e0cbda73e2f9f110c830f71cf3e17ba5f5efab7052450511c90b6138e3037,
0x687e8d38002fe6d01b06838869c003de473069ecc994923f6089c922c4a4120292fa01886404807006001f90ea1c4d384f49a2cd5ea4a2721594fa2a288934001c60706040917f36a0d82c0573968bd138500a63a0d51a7,
0x56cfb451ab97cef99f22850e61d916a3027e26951bf0000308602c39320002705248c71a0f42284307d130770ec1c86da270d4694861642c669d1d05338891c8d9a700069c1b9c40a014d129b11c269c001a7024388c0835,
0x4930447ec110005c1269a738290c8917000069ce4a4c22c4a4120291443f45017d00c430b1c997e0918e341e8440e21098183e048bf9b506c710280530d0894d9a271c21d4fc9a7000f8c27a47166af5253f07d81449cbef,
0x2a1221cdc8090ee723f39d8fab4cb1000688d14b1345000fd9fbb4a2e009813926392590e096309c148e34228430452341e83e8983b8760e436d1386a34a01403356350d5dac35947414d23aac1464053a900230639a5000,
0x3b1204a84805a71fa3e950000ab11322544e1404d88231c0d4eb1f10880f4c69f63b10384d40d41b02e0509b0007f0fd08f31c001aeb5c2c40d5ad97f6b402cd4aac000758ea844092634051a836c398729fa451225cd481,
0x2fe6387118e00107df241e7ccae5f3b9c001254241d773a001128500a226c2584a3b46d4220e231a638050353507c40b03d5de26c0004e0a426c3504a5d47682984431a028db0e231d225cd035910e6cb11f190ee701eb9d,
0x3b08982387c3e67d5d689675cc85d809f7629c19080005445494026050e1d9780500c3ec8632c2c65903f8833dc0eda295073a6381a89b840f8c27b9c3e20f4ec1db08e1101faea5de124da80b02c62d778001365884d800,
0x26c3c0793ec10c1b9de09a12cee9a434a14c0600a4605f83d83a3e6540000fb21858d908000524519089b44c14426a2544e2004d8000f61f1129f33eaeb441bae760ec5372714e02b84d8003de0dc199f00f489428051,
0x5c28b1151a20bcd89af1ea6c2d7c209e27340001b8333b05f023848014696400001fa4395bc810006957104b07ee6cb189e13eadc872ec30443c05b3036c2142f22f7360005f0bf56e3f5761821fc02d981b610a17917b9b,
0x966940600a2fd2240005109a1202a225340689ae8e56b4d711535b10a778f98302a00020cbda830f71eec926425f41495009c13e40aec1fc43d980789007c8f7b8b0fe20c42b9a736030c103f07c76dcd80092a14426848,
0x3bc0f0230303e6215561a534211c73a2a31a39556000018028c68fe21e39cd48fd21caf95600044c8964483491089c429f375aeb9d83b14dc9c48d48700012c251a53d6030050462fc634180f43e7220001dd7160fc1d1de,
0x5f4d01a2052d6872b5b454778428433ec9044d2ac00009c89926658d643f8836b07b9ab8316ac54243b5d6b9044eeaac07812c254883488b429889461044004226b7085ad41f34107824ab94b27ac96922663044001dd,
0x88774b10002c40d41a35b90ed68251a83d60282318d90e000ee83c08c588eab446e2dc10d2181a456d7d9620000d5ad9806b402cd4c87000144268480a814912b5d6b8ab0028063586cd7601122c4a4d4b301ca215152ac,
0x34c11c74a295be000028061f6431b7c8790e000be1a1015220002250a12241a8349000140318e3000dc711db3b07e82340a31b02e0740d912000bec80900000eec897160f02300500c0fcea98d3041240500b36d22400038,
0x73400028c873d81fc41a2c0bc8ac4139a00a018711b590e000beb9a052e68000272264999607f1067b9160310bc7aa438008227b03f8833dcab0b14896bad7243adf068d6e4435a5be000eeadf078118be2e1014394299a5,
0x9f21d5602722649996359106d60f7357062d58f504a092178d222e45e11c4d085344c552080a1d611976c870007b0419ee735202449595ee864b52ac0008690d96a912000028061f64317639c070111c59db5da0f806182,
0x3a665c3f8301d67cd150855be0001291224b24a40aac330b842584933c67005adf0003ec8616455800015026050e1c028fb2185916e04b08e678e601107264643800834f6577c8773cd55cfba05de001cd9ed5bf081f184e,
0x8f72263cc7a30645c952c37c80001997c1d60691508210a8a0fb20c0bc17c790355e2bc4001ef3e00cc4d0962f83ad01917254d01f300083ef920f3e6578f9df38005df21d6fadd1fa43802b2f5b46601391324c12c23b2c,
0x65ef9df239b3def981bb9b0001fe0e3df836f85f12ef90e0cc1b97c014069cdaf108e174ceb9b00012c2505636874515b676d6da1b539b0011ee449838f31ea4380022e4a961aef000134241d3086f9a0e3df836f85f12f1,
0x8a5065ed4187b8f7640aec1fc43d980783dee901bba53e0e983eba74d827a28ab74df14061096554e6c0041c7bf06df0be22c6bbcf6c871060cc1b9ee2f87881ac0e0ba7aa06a2e09502c4d22f81483442be4000b747e90e,
0x1069ecc197b5061ee3dd9026d8198372f87c0050790f4894288565da8991387c12a260f9bad07eeb8c13b0016ec4c026e518464db0003de1e03c9f6086778c104d09402c061b636c0021047c7c6e6e0d3d909c13df21ec,
0x5f68790f8d843c0002584a0ac6d1158e67c800112b8b0ac0fcef3e6000150288525dc8947f10f1cecc0db0003d86d96e8fd21ccbc8c8377cc7c03c9190007bc3c0793ec10ce984d0961282b1d1336104c18e64568b43d919,
0x15cdd40016e3ba87c1f83a3a65f1f200a3ba000f99f41ce0f0c997c03087c0004d0987782196e1ce2157722f0dc5b8001f61343c8b73155f087cae96e00058cf68830ff224f71b63ba0f0be00a7ccf90ef04307e7cc7396c,
0x3e6eb5d73b07629b93827115cdcc0041f83cae5ba0790f07d9ba0003da20c3f9ee25aa554db3117a31161ac4176dd0001838dcdc90f2dd1fa439978830ff22636b738d8dd1baab93ba8954c45f0ad1722f2278ba21538271,
0x838f7e00c1b7c300df14042c8e1dbab7500044c933a1658e89d1ba3000dd47d90c808cb201c008024640017d05245093b9b233071efc1b7c2f8977b758440de10b746e67d4f687c10a8992004d6ea0004187f44a15913885,
0x8121ee044063bc1342584a3368b47321d0007bdd203306e614f800a0f4875d2ba674e9b04f09f8a2ade280c292c8740022590c1591399e0163e0c402f3e72147a9943260d6419f49048710e96f43a0007d90c658e8800400,
0x842930004207c613827a4c392e69238a222d254288b34d0930001c344a0d01a85031c7101bb750011ca38c708deb7e0ec537bce8dbac52744e1c8c82404a44892b9e6aa61a40ba024ee7d0ec050f21e0f802d0860b8c19f3,
0xfe700b19ee0766381a9c3840f8c27b9c3887c41ec88000c044187f9100908939e6aaab0e4ba070ce7c4f243910000e0a4c2fa0a4e484e0a470c19837910711ad0506b68c9ae35d9100007db213dc930e1a466eb08a0f41f,
0x226499d1b013925904187f38258c271ee38c91a1141e23508535c1f146895238509100024441d7bd0060e3df80706df0c047c4e1cb23013825f41491424e724271c66e70881bc216e92200048822a0a1c3b1a1f643156083,
0x660dcf807a0f2c6112a2644e1403e0953964681ab1c418240e08000480948912573cd54e4986902e802d85a22849dcfa4448a6784f00b6586705f93b7e2b01dabf3156fc9363b40f0ecd983b21fc6512200080122013027,
0x4f2d28001a44ba1b05da2e4f625a440000fe200ff830064714fe8630a2225182290e4d3c004207c6e71ce0007f0d35fbb4f7f0001c4bf9694876443a238244dd1b173820017fb87602910e09ec2fa0a4e485b0b4138291c6,
0x3fe0c0191c53fa18c288894528c03934f00020dc4ac424e31c3822e0ca1c0002ef586876440644889ed588bb188b116200011e25914a440009e5588735620002a0510a4bb8e29ca1fc47d2521d0000c818a007120003a075,
0xe0c164427b50a1fc4028741448c918000e726d140310bc7093d8000660d01b0de2fe6064da87016068919829100003d07d50a1c00039c48d07a0fc21844d3d219981461a523b4f00058e1524715a2b051c9217ad3da5070,
0x2143a0751bc8458911423e1794628f45c2d45609a50aa1400488064484ff8850e8370c10fd4f4a444e2b10007f4410da4145fc21c880001fc4020a06410cfe97f1b49ec00243330274348600c891ce51971462906ca29,
0x10a83499885400091963854139239ca50a0dc1b17f1b47f4fe08312c875428004f6ac441a1d13425942831242105c49fe4101d08a11f518a14002856025fcfe0da50a0008a127086bbd05b010008b8360653448a46ca1d,
0x836f84b23e2562002151c40868284189643aa140002604e44c934022c9005ac3576acd3d42a4685491c518ad159249218bd2c6d291386a39446d58ac45880002906a44c6946d86a00020c3fac443ae24938962fe7f06d2c4,
0x6e7113d80064248ce204f0d219836a253623853d80006e0d8bf8da0247f0c08710687e89180004a44892b9e558619c391424eac6151c405a0b942b34740e7ccc06432e3651487a0fa821a78000eaa154280083af7a0e3df,
0x67a2b05b92150c3799e8004f4cf44e0a3148ae52513f0a28b59e80063072441b1c38c5fcfe0da6300002104130482c088761348b91806c0a26cce30003ff220211c90003706f182084c60000964888b832b1c0009ecbec2a,
0x45c953406800020cbda830f71eec8130402c6e18041410441a0b43a1f4e300000a0187d90c64291cc8828086608058dc300724419c63220018c02a22a4a01e9911c28203987667a20c4d31c45c7f83606507675cc8800,
0x38e644000830fe8b0e3000381069eca7b3871f02784e8f6710c8b872faa148a127086718af9c99101dc428741b8ec8209825c23f64aa2d766ed1daa7a522270af8001068744d340306b8505c878f4370b3c795f888caf95f,
0xdc1997c1b29ed119cb3940d42d9fd10420517a230001a4369b1030f11b1a8506a720e13c209e88c001fd300369428002c67081a991030068d90690c8729880600f48953d80030002c6d1824182144207c45e85c2d83f,
0x39416d1788410285a3d8000d26740a99b0be16113c7a0001dc400741b88251583c0b05f0cf8148f60010504339416d13c7c0c11eccec7a0280540bc792f866c1e3c5412f18393c8454f25df3bf780f04df9ba2ba34d109bf,
0xab0060e3df80706df0c047c4e1cbe82922849d779c644660e3d96371071cdf9ca086726440771001d03a8dc7648acc13b31faed1daa905189e852c7b0001a43684f362f11b1bc237e001c404e710000e147b41410e3d1bf,
0x83f0aa0f0fb48cd3c00083446c70af9c0388724e1c06811025a78fb218e71118002fa874c191424e269a034f0000dcbeb21246724000590aa718af8000cc7182c9c085413c7d9c348d08a0f42183e88c0034f2bf075ef059,
0x764da5e2963766da1e33b46cef21dabc95a854da23482c090991a790ec29548323000701a79c309f018e2408813221c397d3060a4218418f27fcfe8748f20003c87843a858444790003ec8639c91000203c2239301a109c4,
0x452191918000d21b4d8b636470881b8338425f20f8d90310795ca48850645d90352587221642b8528b04608841c8ac45bb3678ed1dab3c000a14c8991000714c1c8472cd9241b976cb209cc3667328b0460881d08591599d,
0x6d2f15b43c66cef21e4ad42a64d9a22d56dc5b4b5b6d434b54000771001d516bb3768ed53ca90518294960006461e44488b1d24b02183f3946202d80c01467ccd0e80c88e0c40003fe2006e22b5bc1609600045c3a04399d,
0x2f80d46c991030068d90646201e4449fd620000e2983908e58c41635aa10cff88010a1d115a160b0ec8ef92c0a8b54001ca39616c292d510420517ad50007f5d912c45e3a043a2a0c86c9b1c8372ed92413986cae65b322b,
0x402c419a0754142658e310000e803eb9f330191149971b2c4000359800b123dc05620095562b1854710169c330701a04c088f600111c7983af782c855803071efc03836f86023e270e5f5ce02922849d77b3c5aa0dc199cb,
0x32200038a443f01901d1a44041506d9a5678000348660db0a87d90c58858cdf84f44a918e2a3a11a1d91d85238e09c148383f079c8c065640b54002dc4864504ea5c5880001291224ae795649270f0a8e218605a10c8a127,
0x7e0280508ad63eae49c2a01803055f3f00009d99b09c13a28c600c163eaf8273f07e0000e233c392cf0001980c88d4cb8d9526000e01c32fa1381491424ecf031a9348826900b40678000e3b3c3222704fa766780012538a,
0x678000919cb06a0d0c01fa1b4da4001c4402724c400022e4a99b92c000701218278f0e384e8a38eee3d3f4767201d84c89a7228c1173440d81b8b0aee6924a911800526cf08992648efc04b2440c86902a23034a36d9e000,
0x48e90c4e8a31489f83809943a01911ad5001069ecb21832f6a0c3dc7bb24a409c470e5f42198201660020ae13101b04c89a45cda40033c00a0187d90c48e88df80750e2c71220990c61949618804c09db4a0b06071ce284e,
0x1462918fab94fc1cc3b33c89b0503844c82a8c225c1682e550cc06445265c6c9540011ddc7c76720e45a234b6dc584b8b6d594d25678cf192321662b52a853d62154000a4cfe805064608ff8dc6780016ab3c6d270089926,
0xea7fc191fd1b45fc219ca09c1a913b4a000711c397d39245021a0a0ee1d03a9fd764105708544608b449bb3768ed5a5290518295a50007b6f71eec92902711c397d39210cc120a1b8f6c001c004c44c9347871c91d2189d,
0xe61d91d85238e09c1483861479c3a8710ca89d140687e0000aa3d96940147d90c64291df807567a099429ff064fc0001c439270c273db054454940283101cc3b33d67a001429ff084f6c003db7b4d281302722649923bf0,
0x30aa0d9d40c16902d312640b6990002805021f54280013c29d603af4a6fd512bc27e2fd03d07b390fc903a922448e80003705c714c185f02a66d8800071071c171bf394b54003105aafc0348660db0a87dac409e6fd1d1c5,
0x33a6c5e23636208e93240c50a29dd7a257842483d9c840e8101e23a0005905f2b71442c63aa85166a140008d1208b2060006681d438c7a3060ccc2a032061cd3aa7714e8e80023a2c82f95b8a21631d459a8581436438872,
0x75e0dc17310390ebc001cb6200ccc28d940880c3ebaf00080439876524808913100005905f2b71442c53203705c10d009c84141d83aa02506489320003969906c87230a0cc1e2024c8001400760fa81d0203c4c80003486d,
0x665f16a80004809489125559249c398622849d6aa45474ebd9a0714c81cc3b0b467a27853a7a474000b22756742f85f8b157ccf40031c1322d0002014060cd3200075f031882014060cdd78000fa265173100009904f0a7,
0x74f1340009f8a3141a53880b6708aa1880ec1f51486433acf10106a08ce38000370668119e00040460c1e01430a1a8002d5254d01532a80eaebcc40001b21c8be033078808aa00038e645a500044e8a89f3af000991008d9,
0xec1f514a300c905ce119d0d505c003880a871cc8aee1fd05c001178f01d83ea024528c023064384720e5b880a864533b3a23e9398f8006809f9400751548292704314672922b888f0001d233c0fa1e96aa2522ee953f3a6,
0x1f6431909c282d0543b07d4521916e02863ecf03aa024140f021a0482c000962014060d20a8001b21c43931f5b88183203c5b70580011424ecd98f80070e5f41491424ee3a0b8d90e4550be1c80660e9014170011358fa64,
0x1636914a280f416112ade0c00c0e3b8e00036438872818c7d6e17f0c83696da1707905800416818c420b97d5aa0a48a12722e4a9c727e500cdc550be49c92c518b348aaddecbdd7b4f719b8001f643190c1538505c00417,
0x1e65840000a2066259a92228cce13f80006846906a7e0f82ed3f91a000c05059ca06016d0422a0f41ed182092449fd9c0aa28ccd55a8000e61d98807d42e8a5181224fece05514666b0500024e496914522d5000b70bf864,
0x7f4bf8da02a000fc829228c7d3b10c138551a51c27104200033704c09c899262c670818c1671c45093b1f5de1d56ac1423482d5a8304882598e2080c81eccea301e26000aa7f2c20f08e98966a420a33386700010698d,
0x22ed0140478758911d5ba98f00004f8fb227144be9f88a00a48a127066d29c405b3846201e076404420000d90e21ca0618f13e3ec899f92a80a4e134a71063c0010804c4998f8150620c8e41cb3fe1041b0dc41263c1d18f,
0x8f00001402922849e3c12663ebbc3aab5063051c73378b11662d45b4888a8ff85b06071d5a80053eaa05eb370009d54009d71c000398b43fb050001c83960c01b9ff4162d15a8003f0ea019c780ec8081d03c3911e000201,
0x39072c1ebdb7b6000130273220c60a1fc322000e11c8396e20c8b3a49c92c8f991000e3a3c17d2184b20aa0139648e3c00004c09c933378b11662d45b8f00c40a97f488368fe478000708e43880606444e0a14ec1d5221ff,
0x24c0c55ab8e258cdd7545863f1643ac5a8b68a98785b06871d0583056a000399fd3f42641a22c6ccd95b21c738ae202fb0656a000e11c837f1e00033831e4215ac780e61d8c897d3f07e402875168f6c1d834078824c8800,
0x227144bec50052450939543f00d01e2020ee1d86d98830816e3d1c737f054002b50e30320a82624c0c40ab1f82a000fcb1f2a84320a80056a7e01a03c4041dc3b0db71d0548e90c4965f4c211c0531e8e3b8856a00013027,
0x61c82c2f83033671d888da0b61e83da2845e8b4df961750ea5d5bac66a4f8a32a754e0000d27f496914810a45026fc0007137e3ec8997d2a8550001bf04c4981896382c6fc001bf5b85f5909bf0005518f90c37e0020a8fb,
0x24c0c4b199d5b845093b1f5de1d63d2840e61d83ebc238e16d13a2f45417c4ca2d42c85c7983c31a6fdd23a574ce9d5c94375eaa50b800784d902fb65456d99e100054e0d08d20d41e92d2287c060294523115081e942000,
0xec1f5e133c38e809c404633a1a83500042f05d6e17d64305c0002805245093c4d00b05c089820ec1f421a0440e0f20b80089b1e839876784808e38467101a8cec4d000804233404041d46d87b3088963d04f8f400013027,
0x484a444caa600019831855452364390874608b90e86c0dc018d621d000fc2298590ab1491d1910d21b4d8bc46c71e20a95482e3ec89c512fb1401491424e1a93247a3104a82003467816c2c2a65501e8f013e44afc000073,
0x48a708b1b2117e6909daad5604449797c54c0001291224aff5753fc22891542a450002784f8fb34914e294518a0a9812bfd5d4ff19e19d3063a1530003845f60d3d922849e0cbda830f71eeab729aaa4a28cc454b043a8a7,
0x8260e048e88106ca03363906e5ce1b64904e61b2b996cc8ade2bb30b0f19da1df790ed42a3c95808c16a1482764c83b1532aa4dd551b7596580a98000d21b4d8b636c8d95b322c1108ac342a622649922963384a98002a6,
0x6426b16206e0d28c0b00003908b9160690dad98d8b656c6d90b00002a61b02c8654521a6150fb558c85621530007224239654c8a4e5a2e0c80b81f03d11070a0d3d9643065ed4187b8f76494813925f4c111424e02cc03b2,
0xa3ed5648802291a0f41f843088e19c504c0c0c12d4000b506c8713443ee441535a80011e2290e622c4d2280bc54c7d9135c31e412ad400091d230ad1469d8a98007f61e43c21d2a6364390872c01b02c8653440187daac,
0x1b87fdcc8003f0ea01d0392645f48a14871c9d55307613a22d33a8314a4c80011c49692055148000a053a89d14899d5300000a430089823540f87418163e1d445a2a40eea43b3ab71ceb0990000d816432ad40d219a151b1,
0x7648584ca425121d44ea782640001291224aba95ba9f22849ca2b344541d4990007320901291224aab0b202e5d49d4d213b24e5215120e116e640013204c4981839922849d8faef0ea77cfd833732000c0aea1d04b0d5099,
0x1b8f6c0022e46022046076512a21450b60d00002aa1d8f270c4589a80cd0204183812e64000690cc1b4d89c86c6d91b2b664582204608745617c3439913c27c7d91370e69229c528a3140991f82fa52014a8876a2a1da3b3,
0x3fc7f07404106c62d7200c1b8150fdae5074b940009e13e3ec89b877b60948912505c618e411424e8759a08b7b6000e11f82fa7241491424e10dcc9c86941482714838714e294518a01a045aa01782f55f2aa21c268c13db,
0xe71728753fe7ec4c94871cb9400114896498fc3a8752eadd627554c2702a06854c001ce31f0ea7fcfd899290e3a2580011222d7290c24c5f41491424e9d84e09d898d294144b0a41383b2a22a68b49dc4c000e718f981,
0x7f81411424e10c1ba001b824cc122c00ae648992663e370003db3841550e88b2a7081f1c8880ce7203c0817c49a04be770e60c510a004a1054149b384000e402e07c0f4e144f89d13114a2e0c8221532e5218498be9c2,
0x6c8ad00039c2c67016e32333ab541402922849d9e2ef38a60c0280602466c2c1c2078635018764609fce10003120306dade40e0f8e10002c0b50991cb3843643888745c3701291224aab01702d924720c18630aa3a4d18dc,
0x180c0c11b20007085f0bf2185f5c38296786c83b0994611e50b2b408071cc18526466c8001b2834f660cbda830f71eeab7144a00588af4966c8003235aa60c8b8405008308e9b20008595a04027660d158e86cc6c9b2b63,
0x1b460c7ea2b08c6283da07086ad000034070cf1072dc3927240002724ce70b1adc33ab108a1275de624e2ae406005cefaee0b66240003406e838c48004528b83208836409813926062e70b1a16418c8cce83c0683c4c49c5,
0x290408be2c10006c83486d362d8cc49c9568714e1b646cad99160884561613f8e833ac84b18bf276ac15692f2225f15a0005c86a82300c0226113f8005b85f5909c2001081f184f911019ce05f5b8e1e040be337025f380b,
0x568002103e30bef9ccd94d1b4aa5141451b4001173235aa220c18a7080a210611d3920020d3d9832f6a0c3dc7baadc610be5828a5a51450a4aa1180765820003486d09e534d89c5552d8db20cc6cab05b30a74582214428d,
0x67860e04c0880c714e182e05e16503b230f61a51619d1d0c8c002b40d816432a290d30a87db21588b10002b413c27c7d9132fa0a48a127678b04e04538a5146281c90d21b4ce9b16c6368e2b646cad99160881d08ad3f858,
0x147058002c404aab0c283c06881cc182e812716044065880016206c0b2194e01a2642b100040c45c8b23c8690dad98d89c26cad8c14029228d91939c70b68bc3a21606a480e2b240beb10002c404a44892bfd559249fe186,
0xb64749028851823049a2f5040007d90c63ead00005573270e44399000094891255586188a127668c8c0011324c0c4b231f3f8b10003fb0f21e10eb231b21c4390875880988992606258cb231f7390596e0590d290d23a46,
0x8a0a805e0bd5541da4d89a556ec82029118860ddaabd812ed214408767019159c58530b215aab000a4e151c3694139498001188b0490938f27f5178400b660ce38e91cf250490004ec2704ea820ed26c4d2838f22952524b,
0x9c89926062e70b242138a0c20f9fa2909d5408a41469220f8000e81ccfdb8e29107c00422069084fd41f0e82220f1fb45e9181805b38f08400089116b11919f93f00a01491424e0d1ccab45042784f89252714e29451,
0x8570a61408c514a205b0a751292c3b11f40f0a40022c45cd983486d6ca6c5b23638500003a0884588be1485b85092a1480004809489125558c8cc307567860e04c0880c70ce282e4085213aa786642784f8a856f1d0a2945,
0xaad0ec1f28a7e01e03b0690a4a44207c72220339c2fb0205f4097ce6107e80c1b660903843840000e29484eaa04520a34905200009e13e3ecbe8295270a6103e380cf9e0410e812610060db30481c21c2900071616148,
0x5a90806c87110e0542aa1d112b11919f9608d3c8a127732fe00040c458d99b2c7904c44c930312c8c7c0a815000c8e3c9f90500a55a17c0688e049a2f3fe16c219c7394d903486d6c66c63c80045d0a0349c738a8e027238,
0x3c0c00000236fee0649b837080187d90c744c85c2a47486d104e09d146d195ca58252505770dc00044c9324762e58d2189c13a29051a5a5729603139c284c6d370840fecc5378b16a0001a83f67f0fe5fbc7b7e10146e416,
0x706e10030fb218e8815b8548ed11802ee0c01b8eaa463b646c1580022c4a5a3300000d406e2ff388b50e03006421e43c17d4660dc271c346600012aac5c2b50001c0642145c39a25c25f4050410520dd713007161882f03a,
0x358d79fcbf76bed85b122812a250710816027b8bf84008482dfc8003ae0a8209ed3c063814bf70008a51836211c245b09f16be47ceba6e4e245c5525a7f2001c39a25c27b4050835c47b82330000008811b7f70324d751d7,
0x68cfd8002fe3da144419a63dc0c4808620bc781af83c6c2ba5b12284523bdfc80048c680809010000acf62fe388145800061f643123c7b386fe64447b0000dc1b11b2feae5230e22705082f22845aa5448c7b00070c3105e,
0x3f89188a0a34f31ec001a334c028808001e4600058ef3047f021b17000e898b913926bfd7f8000d88cdaac7b04c09c8992648ec5dacb586aed58d21a2014d79fc8236fee05c1b8470ad11fb2ee0c01b8809a67f20007f10f,
0x1462b5958bc68c2b9358831089a94e0a29329a8001634862704e8a4146d195ca46282e718d8701088b8380008f658d2199813a29051a467381803830245c2123d8005fc7b428a441068d1818312023c98b9803944187784e,
0x620a39f8000224ff521bfc7e0000862ac642701bfb81706e11c2b440e08740002604e44c9335748e591ab47b6fee05c1b8470ad103826a572919ce233106205379fd1660c9371ff1011ec002312712494a89c194d1919800,
0x7140901702d8e6e2df80002fab681491424e0de0d3d98e670e0cbda7167c8274187b89103fb8a7baced5b94771400123a1d926e1ce23f02fab681491406f069ec963387065ed0be09d061ee3027ba1e15b9f21442cd2207f,
0x7c0dc1b03431cc0c003013e20f8c120b016104bf83e0000a88a9280500f597a440fe2690938a00124dc397d5b4710f68290860dc28a4410670c80a346061398b89a604100429834163a58b8007f6fc04f09f1f724dc39c4,
0x8f6fc1aab1700a3ec86247386089bfb81706e11c2b444d4ae5232432701399589c636d18420ca52ad1800243462b704e0840c0c6d21800388bf981a4638646ce180009d22181b026364598180010a2111a3037147b43f89a,
0x6582784f9139005f4f78299308fc000bf24d200beada3de0a4288790f08a4f823f53a238f9a9a2628fc0002404a44892bfd924ff0c311424f2704f09f930adc610be92d2700016417c2fd5b8a29383164e0007f2bfdacb58,
0xc0178f003c068ba4f880b060bc1748002fe7f005c1302d03c779aa825041148606c4781b0b5f354001170f230002c779823f80c08a21110a8bc2584a64e975920b220c96d088007448fdaa9ec2264999623f000fee4e23f,
0x82703c4141246f042121ce84d09d1b8005dc7847f10f6becc1b08856c48dd0880045c8bc4d08210a7f0f991424e0c1a01e362a0d0301df5d200080a110d8690d104b014d78d511424ebbd749a102c600790eb4526a80039c,
0x2fe910711fc422000609d53ae0d14780022e0a92d2583da2a4552441061fd77c994d6a3c6089c15eaf86080004c09c933573dad59220830fe7b8189aa0a219c2619832ed797486e42245d2d42346e45093aef46e000bf9fc,
0x761171d7298536eb4969f12720013727165c2a92d8a365693c9c9390003ec89c8070e5f56d11424e145801010d88b84d0f268121cc1c7c1d27590403f30482c7c1aa0007b48a92865e7b40008145a8a048ae90000a8201ed,
0x75cec1d8a71240489462594bc2b52c8000524509390100c432442ef51e1303604945c225140513ac0f0ec18d0860287298b016390da22f0964040003406e76028800900b6828b002021b11709a1d2d00c19010004e5d8c5d,
0x5b40a63989b3e5224acaf74325a97b800048094891257faab2493fc5c2660cb84c0d81242580a5d28bd7122e126214179f3126001aa9ed48820c3f9ee8bc6a91b9392025f50890c910a3c2606c45c268638894240d5d69d6,
0x250cbc4d80022c4a598487000e1e4017d5b40a48a127834f64b1c197b42fa0c3dc7baadc511598f87c8fa8788f80012207f8f81b12d0b115e9c63e0006208b9a007990e26e3e47c00020c421f52b20004f09f1f6e1e4017d,
0x142215c5a7075aec5d73b04e00001a181426049d6839300eb81b3b03eeec43ca6e23096d278a38e60001402922849c19aef51c1b1771d50c4c400031045c1e5c5bad75cec1d8a7151c9b84e8aa49ea380008310921cac915,
0x250cbd978000680ccc09c202412cbf8363ee1e43d4731308bd13a2a0d8181b11ac6c2d79afc730009103fb108e68641d839426864004894b65a10ca182d48640038b75aeb9d83b14e29b85525b49e28d2d80045ca3917879,
0x3e60c0e78340666040a00074ae99d3ab94dc508a045d5651722e8000f2e7114a2e1ca1b0d027000096cf91f50f096c002440fe96d380797381b1149a01ca96c002f78f80140310c6427310cc7365e7c83c4873eb1cc00115,
0x8e4d3638c708de8fdacb584b2fec4989b8e60981391324cd5cb1b5633065c25b5e4b6e91380143ea21517a274541b03005e6c4d85af9e13c4738208140009103fc5e0288bc429f306073cea0340280003645d44e68042814,
0xf47c13693d27c001aa9ec3d8001c61ef52d1503787d0f48962b93e8ad15537c0c5504a8c32645500003c87811021d4bc873eacc22d38c9302643db02460148a72d514ea205945967f160672a87180022f8660c6155a334e,
0xfa1e912a428ae25a2b26f8aa9080032c17c2fc9f0790f021cf84873eacc22d099138cfd57203306ea0743a933aeadecbac7b4a01ee0a27baadcfa80022e4a9402ae8b3161570006780b4beb3f0007bd363a474ee99d2a25,
0xbeadc4e8a314897d2f8008b619032aa87190a9c60002264999614100114dd1c5270e7b0fa89e13f146282a80da908f78790f0a5d39b304e45345e09956e274518a4652af12f9415500012107910e7c19fa42000a5a2a06f,
0x8ea4e8002b71864e95e25515c4e80009e13e97cf7b8c52d1503787d0f48962bc568aa9bc480965504a812aaa2fa49e2b80030c991540005ff2724049c0002f85fabe7180003c87811021d39b301782fd4bb8c4528a03694d,
0x1660b0000700d8195a8070000015560e3304604720350627fd051c20f221c34864452190003a228324cfa800136e88a0b873d915d9613e17c2fc3c87810e9b59829d1382849d2298b6190329f58ae00034c2a0b24e8510b3,
0x6609cd4b8bc29aadc4e9121485f5339141480019626d17c2fd9829d1382849d29d0000b41b97d0440022b82269adfdc0b4e706e11c29f51062044232f90e8581606492644c933a3688592152470e09a8ffa46100e718ca6f,
0x5fecb09f0be17e1e43c29c45c7c0360590ca08970ad43448a42097d1d6394c00430166294e00013c27dc62ff3dea5a4e06f0b21e9162ff0001e43c22e90e1664c2ff5fe0003486d8541651607a3e0088f787853a2784fb8c,
0x38c1fd8e02922849d6d06c0ca689802e10a2029af052080119a01841348a5b10e56c2895af85e3c01440002369adfdc0c9369ce0dc2027226499d1a4770ad11fb0704d4ae5232330d818977233000e88a09f570e7b1fd8a4,
0x5de9685f2b715e2c598a7118c1e83fac04e87c94c8ac900509232990002784fab7298cc453ac053c1f43d34044a258311f2695200a6000452a79b10c819ad854c35f11a760f902253c0011622e0f4610003553da7b8be95f,
0x6bc9c0c50620bc601afb616c48a51422a12a9c0001cf3c00c8c000044e8944018a000e1c289840d8164329a25c2b51af1172fab681491424f069ecc197b5061ee3dd902a643c8784527d872822086104c51800167d80014c,
0x4667d81391324ce8cb22703da7b8e307f0621b0329a4344029af11f34089460b5a6ba395ae2296b63a4ee1a60606d8efafe0963a4000620bc8acf01e5104d7db0b6245412d239ca63247c8f80030858c36065330d40d104b,
0x6fee05a738370891dc2b441b89a95ca467384e036065056918001c64629bc9c0a2140a524c9380006106e06c1b80007486d855075ef3a30b257d58c1c7bf24cbea2c3db06df082922849c3d0807c4bbe1422f3d016e49800,
0x6421b0329cc84f098cac238488a43c87a44a188d99ac2049b9388aa32a00127a5a13a654001ed3dc7183f86c0caa3c3105e3666b115811014d78710827eed7c1e03b6c2654c13620848a8e21db09aa3c001d87eefdc0034d,
0x43e4853fa698db1529c17f00501629c6b30024980500c3ec864046acab147c0332b0043486d3623851606548c4088b9d53aeba8198140009692c25c1524080005e09e8accd8e248c001d1b576b0a3c0040380291947984,
0x7ae694cc1a47ac125a60f97128b0361ea2b4f54ab1587a8d11a2c683ff1a4181bc2f0064e08005e4bd8ad15a0003f887abe7f40000d818346a94000770e88b5a60001062044221645a0c83b9ff1f20007d10b56cad800001,
0x2f668c75a2a3f68a025834078225809e9204001182290e4428001ff0e87f4189750346882484c6991a0003d808e12031bd734a660d23d6092d307cb893d4569ea9582acf51a23458d07fe348303785e00cc69000f6023848,
0x92bbd872410c0c380003708e122349a43821243f8801f2e24ff8302f07900d8432f63e4002a52f00c234083204690d104b0343acbaa294540c64d8f210a378bda4122849c1b8605de77c1b800092131a638940042a4d8f2,
0x7f4c3a150f90a014c279a43401ac23b5a314689ae8186b85e1ad8303bcd74001980d611ce9997060060bc0f90003e4b199808e12d529972f0d780d0302ea73c18834078d7db0b624528a83c87d0ee1d03a88542a8a08a127,
0x1fe441ae0422f6078da0212ea0ec1ab49688dc5b81565e4bd90d0d22ac000ac156444558003d42a4f55a4af25ecdc4ad8d26e0881a48002fe0747117545a0ec391fa6b80001302722649a35b572c8d5a352b62e80247e90e,
0xfc211782f63864183b06a6340c9b41c405916a2b0ec18d041a891120c001751c6048ff4833ce8ac2e87344a8504548300121831c8536b20cad4822b05951248300045894abe692000bf8121c45d51683b0e47e8fd000,
0x3847302583b0725d4bc0e31c284c38875455220003d884afa0238487aeb70e11d93b4f5824b4c3f52207f9102acb08fd83c2ea80071ac2001091f4c237d4b09f5ac200120e4403c2ea80071c880007ecc6c0a81d02e06c88,
0x22a4a0143495852217c9d93ae12c1d9751c67f838875454be400049098d30fd2e9214f60211d80760e4ba9fe2f004838a2a096b70da0190426acad1582cabe57c8004000ec1a9fb3b01c81ea2d2f01cc448e1410f6000163,
0x344d79af9d8082378fe0810e67f9178382ec395138624c44019c942280a919c8007f6ff0e642784c7e9b14246c308dafa4f4a4d78541a24a2124108004548a44287d6847e8000fb218ad9ec0002e6014030fb218dbcba02a,
0x15ec1743840a17c8005f200c020fa216ffe40bfe7b0e1cbd1162520a57018608e12c8b92a042ce5152290e81d4428de450d09d909a766ed1daa795222819c8006c41c5b0b3909213174b4c3fc8bc220400d87ad9c800,
0x1506892884949e0013c8713d6124262e92c47f8b1000344680068e52ee89c208de3d6001150741bc8a0208492ee68006a7900011d4880500c3ec8636f7b05d0151152500a161349584000b9ae00063e885828053204bd291,
0x45412ce69d90a6588001cc3ae14cf58002ea7f87180d0005cd488030083e885bff6a212c3486170f204bd02930c589fdb5339874e1384584c61c7024f4541d03aa2842a124209a02ee034b10006c5091b0c236be93d2935e,
0x4fa9e0588b10009a52e89e686288003a86beefc19ba96bcf00bb3ab782eb0dc9bb4f05c86a964374e300b0a22eea242188a4165c8000730ec8b561000672b08b100500c3ec863d82e80a88a928050d26441eb07603438875,
0x5a83fc8825c13cd0d603f57e86a5610a22e4d09078f411410d1304f46076c4b1244f86a4003f1094fc93d277106259d622f75617832ba93aa6a513ba805a39d071a900014c24ac22e4835078841e810d181db12c2889227c,
0x79cb4ddabcb666f35e60b100017cea82d2ee3dd2c09e7f43015146029318557a7a19820d524600009692c1184b00008a9287f42c40036077c11c242e034a0a08a1272f40407f10f040661db39f76ee81dc3347721c43a8b1,
0x34c0016a1d71fe441afb616c48a8fd07510021434861684678ea82005a0d0199872ee0bc0e2133243d8fd00022a4a15ba160003f887b42163181148f71345dcd1a160451f9c9bb278c7563eb94766f1de43cf72aed1e4bca,
0x86109701e00c098c000530da6602586133c898100e735039c004276bf099af42432f08c29a30112898272614c62b05ba874c6001d039f33065c25b5e3f4124262e96988a9178720d8670cf01f0405dcd30220c25d9130e5,
0x58c9693135e13c65d5b84e0a43006622654821d2d0000921316134c4c68a825ae033045093853144cd08508b16e0cd058433b64908f2783b6001079d80862dc003620e21c9b0b2345a3fc883424c639d181d81120891320b,
0x7250992d4604522883a07510a8a231bc58c42c4d48004541342584a5c0695612282280cd933226842245124423c3d1048a20011811504b5c06601984f3ab180000740ea215143428c718231460000d8838872848d8611b5f,
0x24c5d0b2418000e820cbda73f061ee39e7baa46494190000147d90c558f60ba02a04c0a0e11d961412438ac28b4e399bc598b0c28003596b0d74b102404a44892b9e559204d4a162f43f88780334c76d6a1d71fe44213c7f,
0x24a0a08a1279025e87f0030406620d3b67b3065dbb347701c5dca032e4330001a41fe01004998834f660cc18522b80120252244941411424e5e985a5c6683f88787313c1c55f38c8b4a7e2c0cc8b2ae13b8a74b800013113,
0x507081c83b69212cbc1750220496f19e3345fc34b5e084d7d863610fad8902a2a0eac30003608b6ef8238486146952e049584d306611324cad8cc41a7b30655c0710e48f8d28008b4e399bc598b0ae0002915c009012912,
0x5ef64368613386791d8201cc684d08004607603d079044821ec80004e44c932b62c858e0c19832e3f48704b6bc0600d3fa2f05d41803139e0e9afb616c48a83b8740ea8558fade000014032ac7b0c84ba4183980a88a928,
0x7fed45c3c816a65e81202952212d150770e81d5142060921151e1d30fa1a51eb0d000d88393613425cd488041f4ffda884b6a673213a4f84c6840002404a44892bfd902859fe17a006660cb84b6bcd7ceb849098b0916b0d,
0x238aec978000e81d5142c40925d4d101a05a001fdb0c5bc68584b0d2e60901291224aff640a167f85e8cc0fe21e12d1507445012570a3c1fe1f51e8610d2754cf02d4b03d4bb89e4ac2a084b3e57e5259f0000060107d10b,
0x646000ebc274b50992d00004c09c8992656c5920c0091fa439fd12f326688cb84c0a6429529a32f03c8184683460000c0eb2f11a0181930008d59002d4541342584a348b0914053258cdc852a5326224181fb4164609792b,
0x52a44fc84b0e21d5151a30005cc1202522449640a162f43f887b2346a98d858734501291507554027850276616001c62b75403015000009213029b4c450b088522a11212d322e04c600038b231fe4412d049098d3161263,
0x2f05d4181cf3a60d034a5b4e096c0044a7a0f45e93d33526959f1a300a3ed563d8830c10ba02a22a0a0fc8710eac259022a09a12c251da3b28a08f0534ba978852441522e044a86152000d1b0b0060107d10b70f204bd024,
0x70f205a997a0480a6439cc0f81e213c2649e8a8428973de8181a0453a874c360694788a43eb87000a4570024224495fe828902ff0bd198006a440002604e44c931412b2ad8b216332c5d0cc0091fa4382384b7f465c0c01a,
0xfe11ce60390767d0e10004b6b5d48847096e1cb982404a44892bfd902859fe17a32e3f887b5e6601f03c3d96bed85b122a10a25cf7833044619029f02ee3ddfe8003ae13073a303b01f4173d97b2000018041f442dffb51,
0x1042241e0341343c8f497b602268003053300d02595143674cb515e5fa4d09a9b8268000d1197092568299e05d06b41a0165e8ba0000473486602495a3d4194319c60ca001fdbfd00aab1d13d86425d04dad68300a1979c2,
0x5a43421e0003665ccd98001f442d958eb0000981391324c5055b09b8307b8048fd21c0c5fd3458790f61f2f25ec34832ae8030068759780604d0ad09a0968a842882450125209b3936141149b30006902484c0a68a0f0229,
0x2eed9c071af35e0013aac64f0278532b757a32e0e000838f7e0dbe156cf895b000152709aa9ed1d66cc028061f6431d14182e826c8a9280507b9a4b450770f21e98e87c0d5792f61a434d0d2f42d435a33ad08cd19232ad1,
0x90e1e0f78df8a24b95f93d13ce315bc961803000029665a2fa2838c2371445026d18b144001d23a015e0d8002ee7c06f8df0003acfcc4a0e21d4fc3a8838eb1d5ba94541582684b0948a1b5b6a35e7a4f203a01c00020b68,
0x35e12d150770e81d5142060ae110229d435e000d78580ae8a8e90770e81d42204042a6bc001d0450dac3a36a4546bc2b1af0001c838a060881164b04b3a67502c92e00074a0d8590b415cda9d36ce135b422d6d4dae4b000,
0xe21d51504000000c020fa216ffe40c9242c5e88b1290480a5ff18622e4a95b45201cfedfe2d81806bc2384808015ce904407061cbb0e01ba80a290003a0b08203423a41f03c05d44c100003835b0bcd7a95c5b00006012e,
0x37c5989620d66ee3972118256ae4740002fec21620310e8744e722a0b21541a03c0e48be06209110824001753fc068789996103b82cb063a80c9840000af03cea1753fc0c8bf9fc1dc5fc002c406303cbfc1082704a07800,
0x4887fd1b00008e12c2031f4123a0461753fc0689587210ee20d59ac1dc131168e80008a914074256001620310e88a84622f0b2168f508c000240441ff7100c0f51e50aa2300004981e5d4ff01a358138ad3882ae21c460e8,
0x3ca230000720e2c7c3688c2ea7f80d0877106acd622d0981b40004d0b6c51169ab0620f0f006d0005d4ff01a1dc6acd58005b866c8a12763ed9d778710ea8da2d848570b091b0000808d82b05b6d6bb9b53683d479436830,
0x2b4598b29be37c0002031f2febaa0792c2ea068d615a2cc6f0df0d11a20011b06d8b61216112c570eaa053a9816ea20698d81c1b40006d2568a02b04d0b61d03992c5dc14c8508911883cffa0b4880cc1a1ab0da00018032,
0x258221772270c0264000e80da160248571a316c241b15b8c7c38875570264399b10006f97512c0e61d84c8751bcb118a0320825d4bd81a0365e0d883a0a05f9180f8362001178993fe7f41909900045093b1f5de1c5772b8,
0x24ec7c0d2ef0ea635dfbc07826e4de0d42d26f58b01b0605e18b000080c7d6e09935c8bd1507210e0c5139750c0068d60990001dc189753a80681803235c5e1080ed35c00018a15078118c69e30300c0bc0310001d039a2f,
0x8501649600008e1216e19b584d308a31f6ce4b0388ee0ac16c4620f7500cdd4a0b75622dd62815002d84ea531dc0001836b6d4da0e885933a8bc770ee0008b43d87c4568502a8303a60c00005809215c4cbbe08eb70ce914,
0x6c41c98fb615b80683a1ad0b274ce883277a00117899110131138600c26011835f6bc664d68ef35a0011684c1320c42d1753580680d0000ac1342585b584d316e19b1184b18fb670e28a107b6b066da905b68116220e89e5,
0xa6eb07332a512a205b360000619028ff2201c60e3424062290091850e9f8540a64cd0700011424ecd038a64116228852410a64280002604e44c93402747061dd964803128048fd21cef2003fa77a6c4b1b161dc4b095840,
0x2ee8a1893a9242ead453ac242000c32051fe4400f3422ee2281120103c00195b300f81e1169ef0445dcf80ef1de001db39f76ee81dc355772b09a641c22849c853346c0ef838a034c8ea019972116229d4976040c55d59b4,
0xc06744b00033c668cf8551d88b11600012e25913ba574ce9d3626f13c9bc0005609a12c2505b6c066db38ef5840788a253242c754536b6d4da0f50594aa67482b600008b51587b51400038a034c8ea01988b1145d80b0e6,
0x33a05c799760445dc819861fe4407b3422060008a0336789550188b1ee1cc3b07d30ac799e903150a2081800656cc1d007c0f0e7cf7ba40447c03e87a4de8148a0334c82582384864c955940bb12c000f0a2c1ea8bd138f3,
0x40481e0284380c77d4680005ea0c1e1df2f217c300ed208ca93128d16ca340019d4aa05cbb02206678c5db260fa81d7322e0bea0d30252154b9800124520a0c542830003b07b2e65cc0005d8b55202ec000710ea10117847,
0x580fd5fa0005cca343c87d0f4805160220665dcf08f80c089d1600081309c19a8d84c8be1208712108d0120a4a4a0d468003c67842186040ea0d2ba521762a93040900109c19b5f84c5d9af42481205ccd4238103d52928d,
0x81cb18c291084a001fab3c7ea00187ae66c41c9163615cc001150777eacf204a292ec1a40b99e5ccb98000790fa991fa800452184ef8432ee81c0e02f0785e57300033a05cbb0335ccc3d9e07d61e000392e65cc001f9bf4,
0x4a49805526200109daf83c84cd7a1219a846b1931252260181419df0445dc0e1092f2afc7b22e29452559a62000a804f0a04eca800011424ecd1fa3f25cd095f404733a9540b976066fd605072848fa6058bb846faa06beb,
0x32007508000510a408f290000281c62b74ac5905c256000674f301703a3d82a976626678110352ee6400e31300011db0a62140e315b96417095d2925616429c2aa9281829c000b814cafd5e8cd170001311e33c2a0c30257,
0xe622101a64402e201a3155d63cdc4000140e315b96453e2e22c2788b2c4c0010384a619028ff2201cc3b20605ea803eb1308e3d5b10a71ea001152290d26787aa5642078d0220c0843d40003c520ed5da3b376484076979,
0x69880d89ba8752eadd62786649d4530a84caaf4a23550001011533012e4840019b1deb088181e0b445090a53206001f88490ae2587ab9f740a80388750808be2d8478b4e209dc588b29e13ba751509dc0029f5424ec9d800,
0x4de7c0430006aaa81d039f42866cce0470d28a11522912ad54002141cc1cc4a3303e01e0111ef42800101a05066990bb0e61cc001140481de8b5452c20f81ec2aa1433c0b80f97742800090c5b08e1222d10373ee81aaac2,
0x40a1642a9647dc1fa060b84a2a492b8b2524000cd8ef0901304a9144ac6182c81d33a0740025312a6752a90512a0002c85a33c78483c274a509a11c2412a001981f00f0088f79f00003bd168721de000388866607bdd2022,
0xb2168ce1e11de130f0800812619028ff0fc8b50304c3c6785418604a495d300aa154002048553386787781f0985dcf18438120014522b0981e83dc0981200213b5f84cd7a1219933508d2925120f090000a0228959c62b7,
0x6ce0892a8476c30904b11400066d2999d4aa4152a8003386780f8f02ee8bc1104310e241050220001543498412221d008223c4181132270981d04b0960001642d19c3d4d9db43670001cc3e9f03e00000e8476c2a4a120aa,
0x22669af8003f21c43a9f80760e4ba8123ce1022d847090ae1610490aeba9178f65d40002b04b09416cf39b50b279c0045277a5cc12025224495cf2b19028596c17a1fc43db02776aad88432a0740e7cf0b6b6d47c102914,
0x8a6ee9ef11400a0187d90c808ab1ec4188065d20082a22a4a014400692e8a252ea642be42384b0808143b07d40cd78e7adb07e5e00899e0b21543499f452610763ba0000e5af9786c2045b119e4521a5af000072d7cbc35e,
0x13c2995babd196c1c001763a506c2c8570ba74da604508489d768791c081e0d8000880e0bb0dd4041f03f20122e4a9a1176000cad980df0f07bc1c03683637c0022a2427e43ba060881164b1f90001f03bc870ee0021e41d,
0x74cea05983a00075b34080f78002b65ae11c8b8eb6681008b80083af795b2b6000b5ce642784c93d15082450125709a222e4a80982134017c8b80039b075ef2d856c37c971f909106d839f80eaea18f3a9756eb13ab32,
0x56c768220453fe80041844000c1c8b84c5aec102397639909e1324f4544843ba0608a74cea0690d88a51e07d49e0016c0477bc5da0e8450988a89087740c1300012e6601e03e1ef40ce904b8ea4de89c300613588c02604c,
0x13c2995babd19632c000560b60ea1842f4c2ea5d5bac4ea9e0530a84ca2a00022885d0b534a654c22c1308003c87a41d03a00093dfe3fb1d6cd1ef44a0e21d4240470887e1d43a9756eb13ab324f0278532b757a32d27800,
0x94735fe3fb1d6111a63ff0001156c04d096128e6a533a01586fc2d860d309742f85ca28fc3a8150a28001c05b0b60003fc7f63ad9a44a0e21d42684b0947e1613a8150768229ff196eb1d5ba9478910298450009d599278,
0x3b273424b21584ae02500009a129612030760e4ba8123ce734ed25d642479c704d00012c238402240001211224a5e90b02400100558c032e7011588000083e885bff6a2f61c6c9242cff8bd1162520a527a8a56cb5c2684b,
0x706b64ad2d9000e899b44a0e21d48904d08116c2404a7cac84090490ae7481da030fa8101e9783cc0442a99e090001612030765d4e90120b2168da8120007e15c03b072b08ba97809215c089e63a48bc2a8f67cabb9f2800,
0x1080fc920132f03840ca12114a1d043a7146e91d32ba74a894d4063638761a09331460010b0bc57c2e45d27d4f820c5e00036a7b44d88f0fe7f89126b4e2294478000e41c516a3001a38840889244899938620d86d4da800,
0x2247d0ba800380b656c80009611d15085104201140493ae0ec1c80d3e61d4f98003b27364a853642974ed2d909223d619ed1367b83f9224d69c452a5d000d31610bc13ab0c880a3076478baa8b1c6491002c3000834fd98d,
0x800ac52ead909611cba9f36c4d85afa123da26da29ee87a5441dc3e69075d7b2f22b4dc4248d22b6781b822006a0040011201a0edce9d73d6124ec2c207a848bc0e1424000e635f6be001909cc6bc0ec1c87d0f45d5090e3,
0x48a91723246c8e91f24248b766ef0c61fc32881106214336f10d221b7986b111bd43688adee1bc466f90e1be8146fd0e623b807050ea2443b892ee8038081f8435ffc180485ccba0fb218dbc151152500a1a4848]

set_option maxRecDepth 2000000 in
private theorem checked204 : checkColumn 8 59186376 204 11 11 2047 63 991 95 leftAuts rightAuts specs 0x14000000000006083300061f140970e7f000c7511003c87e0014644309f1f77000000000020000001490000080137003dbc211d6db3300000000000000ce00000000059000000000020100000000020000000014a868506ff000ee747ef7fff000effdffffffe00037f9fffffff0000424decdc24fff04040e007cb000fffffffffff000fffffffffff0000010380d00000008002000000000ffffffff001000ddfeeefb79f000000000001022000008000070a13600000000000e0060000110000061a680000010008100680116c51aff9260000000600008800004000428e600007ee00062ce600007e00000008000007f6000e84c200007f4fe0e87779e7980180000243102000000000000800010453b030a01fce4f77bc70e01fc5fcffffffffe00ff95bffffffe00e4ff7bc70e15ffc0ed73c31e95ff 0x3fc0000000000000000000000000000000000000000000000000000000000000000000000000052000000d4800000352000000c48000000520000001480000031200000000000000000000000000000000000000001480000031200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c48000000000000000000000000000000000000000312000000c4800000312000000c4800000312000000d480000000019644a44800000000000000000000000000000000000000000000000000000000000b9644a44800000312000000d4800000352000000d480000005200000014800000000000000000000000000000000000000000000000000000000000000000c48000000000000000000000035200000000000000352000000d4800000352000000d480000035200000000000000352000000d4800000312000000d4800000352000000d480191291200000000001912b520000001480000031200000000000000312000000c480000000000000000000000312000000d4800000352000000c48000000520000001480000000000000000000000312000000c480000031200000000000000312000000c4800000312dde44a4480000000000000000000000000000000c48000000520000000000000005200000000000000352000000c4800000352000000c4800000312000000d4800000352 c204 = true := by decide +kernel

private theorem glue204 (r : Fin 8 → Fin 16 → Bool)
    (hm : ∀ (p : Fin 8 → Fin 8) (q : Fin 16 → Fin 16),
      IsAuto 8 59186376 p → IsAuto 16 g16Mask q →
      lexValNat (extendRows 8 (fun i j => r (p i) (q j))) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r) (colOrderNat 8))
    (hw : ∀ i : Fin 8, r i 0 = (204 : Nat).testBit (8 - 1 - i.val)) :
    HasClique 8 59186376 r :=
  refute_of_checkColumn 8 59186376 204 11 11 2047 63 991 95 leftAuts rightAuts specs 0x14000000000006083300061f140970e7f000c7511003c87e0014644309f1f77000000000020000001490000080137003dbc211d6db3300000000000000ce00000000059000000000020100000000020000000014a868506ff000ee747ef7fff000effdffffffe00037f9fffffff0000424decdc24fff04040e007cb000fffffffffff000fffffffffff0000010380d00000008002000000000ffffffff001000ddfeeefb79f000000000001022000008000070a13600000000000e0060000110000061a680000010008100680116c51aff9260000000600008800004000428e600007ee00062ce600007e00000008000007f6000e84c200007f4fe0e87779e7980180000243102000000000000800010453b030a01fce4f77bc70e01fc5fcffffffffe00ff95bffffffe00e4ff7bc70e15ffc0ed73c31e95ff 0x3fc0000000000000000000000000000000000000000000000000000000000000000000000000052000000d4800000352000000c48000000520000001480000031200000000000000000000000000000000000000001480000031200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c48000000000000000000000000000000000000000312000000c4800000312000000c4800000312000000d480000000019644a44800000000000000000000000000000000000000000000000000000000000b9644a44800000312000000d4800000352000000d480000005200000014800000000000000000000000000000000000000000000000000000000000000000c48000000000000000000000035200000000000000352000000d4800000352000000d480000035200000000000000352000000d4800000312000000d4800000352000000d480191291200000000001912b520000001480000031200000000000000312000000c480000000000000000000000312000000d4800000352000000c48000000520000001480000000000000000000000312000000c480000031200000000000000312000000c4800000312dde44a4480000000000000000000000000000000c48000000520000000000000005200000000000000352000000c4800000352000000c4800000312000000d4800000352 c204 autL_ok autG_ok specs_ok checked204 r hm hw

private lemma lexH2_eq (f : Nat → Nat → Bool) (L : List (Nat × Nat)) :
    OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2_H2_R1.H2.lex f L = lexValNat f L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨u, v⟩
    simp only [OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2_H2_R1.H2.lex, lexValNat, ih]

end OMA.R45W_R1H2

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R2_H2_R1.H2 := by
  intro r hm hw
  have hmax : OMA.R45W_R1H2.Maximal r := by
    intro p q hp hq
    have h := hm p q hp hq
    simp only [OMA.R45W_R1H2.lexH2_eq] at h
    exact h
  rw [OMA.R45W_R1H2.lexH2_eq] at hw
  have hb := OMA.R45W_R1H2.firstColumnBits (fun i => r i 0)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h
  · change OMA.R45W_R1H2.word (fun i => r i 0) = 204 at h
    rw [h] at hb
    exact OMA.R45W_R1H2.glue204 r hmax hb
  · change OMA.R45W_R1H2.word (fun i => r i 0) = 210 at h
    rw [h] at hb
    exact OMA.R45W_R1H2.glue210 r hmax hb
