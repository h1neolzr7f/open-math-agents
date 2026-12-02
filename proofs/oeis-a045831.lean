import OMAStatements.S_oeis_a045831
import Mathlib

namespace OMA.A045831Proof

open OMA.S_oeis_a045831

lemma two_mul_triangular (n : ℕ) : 2 * triangular n = n * (n + 1) := by
  rw [triangular]
  have he : 2 ∣ n * (n + 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  exact Nat.mul_div_cancel' he

lemma two_mul_triangular_int (n : ℕ) : 2 * (triangular n : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
  exact_mod_cast two_mul_triangular n

def oddOf (s : Bool) (c : ℕ) : ℤ :=
  if s then 2 * (c : ℤ) + 1 else -(2 * (c : ℤ) + 1)

def toOdd (x : ℤ) : Bool × ℕ :=
  if 0 ≤ x then (true, ((x - 1) / 2).toNat)
  else (false, ((-x - 1) / 2).toNat)

lemma oddOf_mod2 (s : Bool) (c : ℕ) : oddOf s c % 2 = 1 := by
  cases s <;> simp [oddOf]

lemma toOdd_oddOf (s : Bool) (c : ℕ) : toOdd (oddOf s c) = (s, c) := by
  cases s
  · simp [oddOf, toOdd]; omega
  · simp [oddOf, toOdd]; omega

lemma oddOf_toOdd {x : ℤ} (hx : x % 2 = 1) : oddOf (toOdd x).1 (toOdd x).2 = x := by
  by_cases h : 0 ≤ x <;> simp [oddOf, toOdd, h] <;> omega

lemma oddOf_sq (s : Bool) (c : ℕ) :
    (oddOf s c) ^ 2 = 8 * (triangular c : ℤ) + 1 := by
  have ht := two_mul_triangular_int c
  cases s <;> simp [oddOf] <;> linear_combination -4 * ht

def mod2Of (s : Bool) (b : ℕ) : ℤ :=
  if s then 4 * (b : ℤ) + 2 else -(4 * (b : ℤ) + 2)

def toMod2 (x : ℤ) : Bool × ℕ :=
  if 0 ≤ x then (true, ((x - 2) / 4).toNat)
  else (false, ((-x - 2) / 4).toNat)

lemma mod2Of_mod4 (s : Bool) (b : ℕ) : mod2Of s b % 4 = 2 := by
  cases s <;> simp [mod2Of]

lemma toMod2_mod2Of (s : Bool) (b : ℕ) : toMod2 (mod2Of s b) = (s, b) := by
  cases s
  · simp [mod2Of, toMod2]; omega
  · simp [mod2Of, toMod2]; omega

lemma mod2Of_toMod2 {x : ℤ} (hx : x % 4 = 2) : mod2Of (toMod2 x).1 (toMod2 x).2 = x := by
  by_cases h : 0 ≤ x <;> simp [mod2Of, toMod2, h] <;> omega

lemma mod2Of_sq (s : Bool) (b : ℕ) :
    (mod2Of s b) ^ 2 = 8 * (4 * (triangular b : ℤ)) + 4 := by
  have ht := two_mul_triangular_int b
  cases s <;> simp [mod2Of] <;> linear_combination -16 * ht

def perm6 : Fin 6 → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | 0, (x, y, z) => (x, y, z)
  | 1, (x, y, z) => (x, z, y)
  | 2, (x, y, z) => (y, x, z)
  | 3, (x, y, z) => (y, z, x)
  | 4, (x, y, z) => (z, x, y)
  | 5, (x, y, z) => (z, y, x)

lemma perm6_sum_sq (i : Fin 6) (u v w : ℤ) :
    (perm6 i (u, v, w)).1 ^ 2 + (perm6 i (u, v, w)).2.1 ^ 2 + (perm6 i (u, v, w)).2.2 ^ 2 =
      u ^ 2 + v ^ 2 + w ^ 2 := by
  fin_cases i <;> simp [perm6] <;> ring

lemma pair_not_both_odd {a b : ℤ} (h : pairAllowed a b) (ha : a % 2 = 1) (hb : b % 2 = 1) : False := by
  rcases (by omega : a % 4 = b % 4 ∨ (a % 4 + b % 4) % 4 = 0) with h1 | h2
  · exact h.2 (by omega)
  · exact h.1 (by omega)

lemma pair_not_both_0 {a b : ℤ} (h : pairAllowed a b) (ha : a % 4 = 0) (hb : b % 4 = 0) : False :=
  h.1 (by omega)

lemma pair_not_both_2 {a b : ℤ} (h : pairAllowed a b) (ha : a % 4 = 2) (hb : b % 4 = 2) : False :=
  h.1 (by omega)

lemma sodalite_mod4 {x y z : ℤ} (h : sodaliteVertex (x, y, z)) :
    (x % 2 = 1 ∧ y % 4 = 2 ∧ z % 4 = 0) ∨
    (x % 2 = 1 ∧ y % 4 = 0 ∧ z % 4 = 2) ∨
    (x % 4 = 2 ∧ y % 2 = 1 ∧ z % 4 = 0) ∨
    (x % 4 = 2 ∧ y % 4 = 0 ∧ z % 2 = 1) ∨
    (x % 4 = 0 ∧ y % 2 = 1 ∧ z % 4 = 2) ∨
    (x % 4 = 0 ∧ y % 4 = 2 ∧ z % 2 = 1) := by
  rcases h with ⟨hxy, hyz, hzx⟩
  have hx : x % 2 = 1 ∨ x % 4 = 2 ∨ x % 4 = 0 := by omega
  have hy : y % 2 = 1 ∨ y % 4 = 2 ∨ y % 4 = 0 := by omega
  have hz : z % 2 = 1 ∨ z % 4 = 2 ∨ z % 4 = 0 := by omega
  rcases hx with hx | hx | hx <;>
  rcases hy with hy | hy | hy <;>
  rcases hz with hz | hz | hz <;>
  first
  | exact False.elim (pair_not_both_odd hxy hx hy)
  | exact False.elim (pair_not_both_odd hyz hy hz)
  | exact False.elim (pair_not_both_odd hzx hz hx)
  | exact False.elim (pair_not_both_2 hxy hx hy)
  | exact False.elim (pair_not_both_2 hyz hy hz)
  | exact False.elim (pair_not_both_2 hzx hz hx)
  | exact False.elim (pair_not_both_0 hxy hx hy)
  | exact False.elim (pair_not_both_0 hyz hy hz)
  | exact False.elim (pair_not_both_0 hzx hz hx)
  | exact Or.inl ⟨hx, hy, hz⟩
  | exact Or.inr (Or.inl ⟨hx, hy, hz⟩)
  | exact Or.inr (Or.inr (Or.inl ⟨hx, hy, hz⟩))
  | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy, hz⟩)))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy, hz⟩))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hy, hz⟩))))

def encodeV : (Fin 6 × Bool × Bool) × (ℕ × ℕ × ℤ) → ℤ × ℤ × ℤ
  | ((i, s1, s2), (c, b, d)) => perm6 i (oddOf s1 c, mod2Of s2 b, 4 * d)

def decodeV (p : ℤ × ℤ × ℤ) : (Fin 6 × Bool × Bool) × (ℕ × ℕ × ℤ) :=
  let (x, y, z) := p
  if x % 2 = 1 ∧ y % 4 = 2 then
    let o := toOdd x; let e2 := toMod2 y
    ((0, o.1, e2.1), (o.2, e2.2, z / 4))
  else if x % 2 = 1 then
    let o := toOdd x; let e2 := toMod2 z
    ((1, o.1, e2.1), (o.2, e2.2, y / 4))
  else if x % 4 = 2 ∧ y % 2 = 1 then
    let o := toOdd y; let e2 := toMod2 x
    ((2, o.1, e2.1), (o.2, e2.2, z / 4))
  else if x % 4 = 2 then
    let o := toOdd z; let e2 := toMod2 x
    ((3, o.1, e2.1), (o.2, e2.2, y / 4))
  else if y % 2 = 1 then
    let o := toOdd y; let e2 := toMod2 z
    ((4, o.1, e2.1), (o.2, e2.2, x / 4))
  else
    let o := toOdd z; let e2 := toMod2 y
    ((5, o.1, e2.1), (o.2, e2.2, x / 4))

lemma encodeV_sodalite (q : (Fin 6 × Bool × Bool) × (ℕ × ℕ × ℤ)) :
    sodaliteVertex (encodeV q) := by
  rcases q with ⟨⟨i, s1, s2⟩, ⟨c, b, d⟩⟩
  have h1 := oddOf_mod2 s1 c
  have h2 := mod2Of_mod4 s2 b
  fin_cases i <;> simp [encodeV, perm6, sodaliteVertex, pairAllowed] <;> omega

lemma encodeV_sum_sq (q : (Fin 6 × Bool × Bool) × (ℕ × ℕ × ℤ)) :
    (encodeV q).1 ^ 2 + (encodeV q).2.1 ^ 2 + (encodeV q).2.2 ^ 2 =
      8 * ((triangular q.2.1 : ℤ) + 4 * (triangular q.2.2.1 : ℤ) + 2 * q.2.2.2 ^ 2) + 5 := by
  rcases q with ⟨⟨i, s1, s2⟩, ⟨c, b, d⟩⟩
  simp only [encodeV]
  rw [perm6_sum_sq i (oddOf s1 c) (mod2Of s2 b) (4 * d)]
  rw [oddOf_sq, mod2Of_sq]
  ring

lemma decodeV_encodeV (q : (Fin 6 × Bool × Bool) × (ℕ × ℕ × ℤ)) :
    decodeV (encodeV q) = q := by
  rcases q with ⟨⟨i, s1, s2⟩, ⟨c, b, d⟩⟩
  have h1 := oddOf_mod2 s1 c
  have h2 := mod2Of_mod4 s2 b
  have ht1 := toOdd_oddOf s1 c
  have ht2 := toMod2_mod2Of s2 b
  fin_cases i <;> dsimp only [encodeV, perm6, decodeV] <;> split_ifs <;>
    first
    | (exfalso; omega)
    | (simp [ht1, ht2]; try omega)

lemma encodeV_decodeV {p : ℤ × ℤ × ℤ} (hp : sodaliteVertex p) :
    encodeV (decodeV p) = p := by
  rcases p with ⟨x, y, z⟩
  rcases sodalite_mod4 hp with
    ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ |
    ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  · have ho := oddOf_toOdd hx
    have he := mod2Of_toMod2 hy
    simp only [decodeV]
    rw [if_pos ⟨hx, hy⟩]
    simp [encodeV, perm6, ho, he]
    omega
  · have ho := oddOf_toOdd hx
    have he := mod2Of_toMod2 hz
    have hn1 : ¬ (x % 2 = 1 ∧ y % 4 = 2) := by omega
    simp only [decodeV]
    rw [if_neg hn1, if_pos hx]
    simp [encodeV, perm6, ho, he]
    omega
  · have ho := oddOf_toOdd hy
    have he := mod2Of_toMod2 hx
    have hn1 : ¬ (x % 2 = 1 ∧ y % 4 = 2) := by omega
    have hn2 : ¬ (x % 2 = 1) := by omega
    simp only [decodeV]
    rw [if_neg hn1, if_neg hn2, if_pos ⟨hx, hy⟩]
    simp [encodeV, perm6, ho, he]
    omega
  · have ho := oddOf_toOdd hz
    have he := mod2Of_toMod2 hx
    have hn1 : ¬ (x % 2 = 1 ∧ y % 4 = 2) := by omega
    have hn2 : ¬ (x % 2 = 1) := by omega
    have hn3 : ¬ (x % 4 = 2 ∧ y % 2 = 1) := by omega
    simp only [decodeV]
    rw [if_neg hn1, if_neg hn2, if_neg hn3, if_pos hx]
    simp [encodeV, perm6, ho, he]
    omega
  · have ho := oddOf_toOdd hy
    have he := mod2Of_toMod2 hz
    have hn1 : ¬ (x % 2 = 1 ∧ y % 4 = 2) := by omega
    have hn2 : ¬ (x % 2 = 1) := by omega
    have hn3 : ¬ (x % 4 = 2 ∧ y % 2 = 1) := by omega
    have hn4 : ¬ (x % 4 = 2) := by omega
    simp only [decodeV]
    rw [if_neg hn1, if_neg hn2, if_neg hn3, if_neg hn4, if_pos hy]
    simp [encodeV, perm6, ho, he]
    omega
  · have ho := oddOf_toOdd hz
    have he := mod2Of_toMod2 hy
    have hn1 : ¬ (x % 2 = 1 ∧ y % 4 = 2) := by omega
    have hn2 : ¬ (x % 2 = 1) := by omega
    have hn3 : ¬ (x % 4 = 2 ∧ y % 2 = 1) := by omega
    have hn4 : ¬ (x % 4 = 2) := by omega
    have hn5 : ¬ (y % 2 = 1) := by omega
    simp only [decodeV]
    rw [if_neg hn1, if_neg hn2, if_neg hn3, if_neg hn4, if_neg hn5]
    simp [encodeV, perm6, ho, he]
    omega

def phi (bd : ℕ × ℤ) : ℕ × ℕ :=
  let (b, d) := bd
  if d.natAbs ≤ b then ((b + d).toNat, (b - d).toNat)
  else if (b : ℤ) < d then ((d + b).toNat, (d - b - 1).toNat)
  else ((-d - b - 1).toNat, (-d + b).toNat)

def psi (uv : ℕ × ℕ) : ℕ × ℤ :=
  let (u, v) := uv
  if (u + v) % 2 = 0 then ((u + v) / 2, ((u : ℤ) - v) / 2)
  else if v < u then ((u - v - 1) / 2, ((u + v + 1 : ℕ) : ℤ) / 2)
  else ((v - u - 1) / 2, -(((u + v + 1 : ℕ) : ℤ) / 2))

lemma psi_phi (bd : ℕ × ℤ) : psi (phi bd) = bd := by
  rcases bd with ⟨b, d⟩
  by_cases h1 : d.natAbs ≤ b
  · simp only [phi, psi, h1, ↓reduceIte]
    have hev : (((b + d).toNat + (b - d).toNat) % 2 = 0) := by omega
    rw [if_pos hev]
    ext <;> omega
  · by_cases h2 : (b : ℤ) < d
    · simp only [phi, psi, h1, h2, ↓reduceIte]
      have hodd : ¬ (((d + b).toNat + (d - b - 1).toNat) % 2 = 0) := by omega
      have hlt : (d - b - 1).toNat < (d + b).toNat := by omega
      rw [if_neg hodd, if_pos hlt]
      ext <;> omega
    · simp only [phi, psi, h1, h2, ↓reduceIte]
      have hodd : ¬ (((-d - b - 1).toNat + (-d + b).toNat) % 2 = 0) := by omega
      have hnlt : ¬ ((-d + b).toNat < (-d - b - 1).toNat) := by omega
      rw [if_neg hodd, if_neg hnlt]
      ext <;> omega

lemma phi_psi (uv : ℕ × ℕ) : phi (psi uv) = uv := by
  rcases uv with ⟨u, v⟩
  by_cases h1 : (u + v) % 2 = 0
  · simp only [psi, phi, h1, ↓reduceIte]
    have hle : (((u : ℤ) - v) / 2).natAbs ≤ (u + v) / 2 := by omega
    rw [if_pos hle]
    ext <;> omega
  · by_cases h2 : v < u
    · simp only [psi, phi, h1, h2, ↓reduceIte]
      have hnle : ¬ (((u + v + 1 : ℕ) : ℤ) / 2).natAbs ≤ (u - v - 1) / 2 := by omega
      have hlt : (((u - v - 1) / 2 : ℕ) : ℤ) < ((u + v + 1 : ℕ) : ℤ) / 2 := by omega
      rw [if_neg hnle, if_pos hlt]
      ext <;> omega
    · simp only [psi, phi, h1, h2, ↓reduceIte]
      have hnle : ¬ (-(((u + v + 1 : ℕ) : ℤ) / 2)).natAbs ≤ (v - u - 1) / 2 := by omega
      have hnlt : ¬ (((v - u - 1) / 2 : ℕ) : ℤ) < -(((u + v + 1 : ℕ) : ℤ) / 2) := by omega
      rw [if_neg hnle, if_neg hnlt]
      ext <;> omega

lemma phi_energy (bd : ℕ × ℤ) :
    2 * (triangular (phi bd).1 : ℤ) + 2 * (triangular (phi bd).2 : ℤ) =
      4 * (triangular bd.1 : ℤ) + 2 * bd.2 ^ 2 := by
  rcases bd with ⟨b, d⟩
  have htu := two_mul_triangular_int (phi (b, d)).1
  have htv := two_mul_triangular_int (phi (b, d)).2
  have htb := two_mul_triangular_int b
  dsimp only
  by_cases h1 : d.natAbs ≤ b
  · have hu : ((phi (b, d)).1 : ℤ) = (b : ℤ) + d := by simp [phi, h1]; omega
    have hv : ((phi (b, d)).2 : ℤ) = (b : ℤ) - d := by simp [phi, h1]; omega
    rw [hu] at htu
    rw [hv] at htv
    linear_combination htu + htv - 2 * htb
  · by_cases h2 : (b : ℤ) < d
    · have hu : ((phi (b, d)).1 : ℤ) = d + (b : ℤ) := by simp [phi, h1, h2]; omega
      have hv : ((phi (b, d)).2 : ℤ) = d - (b : ℤ) - 1 := by simp [phi, h1, h2]; omega
      rw [hu] at htu
      rw [hv] at htv
      linear_combination htu + htv - 2 * htb
    · have hu : ((phi (b, d)).1 : ℤ) = -d - (b : ℤ) - 1 := by simp [phi, h1, h2]; omega
      have hv : ((phi (b, d)).2 : ℤ) = -d + (b : ℤ) := by simp [phi, h1, h2]; omega
      rw [hu] at htu
      rw [hv] at htv
      linear_combination htu + htv - 2 * htb

lemma theta_eq_zero_of_mod_ne {k : ℕ} (hk : k % 8 ≠ 5) : thetaCoefficient k = 0 := by
  rw [thetaCoefficient]
  have hempty : {p : ℤ × ℤ × ℤ | sodaliteVertex p ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = (k : ℤ)} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hp hsq
    have hback := encodeV_decodeV hp
    have hsum := encodeV_sum_sq (decodeV p)
    rw [hback] at hsum
    omega
  rw [hempty, Set.ncard_empty]

lemma theta_eq_of_mod_eq {k : ℕ} (hk : k % 8 = 5) :
    thetaCoefficient k = 24 * a ((k - 5) / 8) := by
  set n := (k - 5) / 8
  have hkn : (k : ℤ) = 8 * (n : ℤ) + 5 := by omega
  let S : Set (ℤ × ℤ × ℤ) :=
    {p | sodaliteVertex p ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = (k : ℤ)}
  let M : Set (ℕ × ℕ × ℤ) :=
    {t | (triangular t.1 : ℤ) + 4 * (triangular t.2.1 : ℤ) + 2 * t.2.2 ^ 2 = (n : ℤ)}
  let A : Set (ℕ × ℕ × ℕ) :=
    {p | triangular p.1 + 2 * triangular p.2.1 + 2 * triangular p.2.2 = n}
  let G : Set (Fin 6 × Bool × Bool) := Set.univ
  have hMA : M.ncard = A.ncard := by
    refine Set.ncard_congr (fun t _ => (t.1, phi (t.2.1, t.2.2))) ?_ ?_ ?_
    · intro t ht
      rcases t with ⟨c, b, d⟩
      dsimp only [M, Set.mem_ofPred_eq] at ht
      dsimp only [A, Set.mem_ofPred_eq]
      have he := phi_energy (b, d)
      dsimp only at he
      omega
    · intro t1 t2 _ _ h
      rcases t1 with ⟨c1, b1, d1⟩
      rcases t2 with ⟨c2, b2, d2⟩
      dsimp only at h
      rcases Prod.mk.inj h with ⟨hc, hbd⟩
      have hbd' := congrArg psi hbd
      rw [psi_phi, psi_phi] at hbd'
      rcases Prod.mk.inj hbd' with ⟨hb, hd⟩
      subst hc hb hd
      rfl
    · intro p hp
      rcases p with ⟨c, u, v⟩
      refine ⟨(c, (psi (u, v)).1, (psi (u, v)).2), ?_, ?_⟩
      · dsimp only [A, Set.mem_ofPred_eq] at hp
        dsimp only [M, Set.mem_ofPred_eq]
        have he := phi_energy (psi (u, v))
        rw [phi_psi] at he
        dsimp only at he
        omega
      · simp [phi_psi]
  have hGMS : (G ×ˢ M).ncard = S.ncard := by
    refine Set.ncard_congr (fun q _ => encodeV q) ?_ ?_ ?_
    · intro q hq
      simp only [G, M, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq] at hq
      refine ⟨encodeV_sodalite q, ?_⟩
      rw [encodeV_sum_sq, hq, hkn]
    · intro q1 q2 _ _ h
      have := congrArg decodeV h
      simpa [decodeV_encodeV] using this
    · intro p hp
      rcases hp with ⟨hps, hpsq⟩
      refine ⟨decodeV p, ?_, encodeV_decodeV hps⟩
      simp only [G, M, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq]
      have hsum := encodeV_sum_sq (decodeV p)
      rw [encodeV_decodeV hps, hpsq, hkn] at hsum
      omega
  have hGcard : G.ncard = 24 := by
    simp [G, Set.ncard_univ]
  rw [thetaCoefficient, a]
  change S.ncard = 24 * A.ncard
  rw [← hGMS, Set.ncard_prod, hGcard, hMA]

theorem main_proof : ∀ k : ℕ, thetaCoefficient k =
    if k % 8 = 5 then 24 * a ((k - 5) / 8) else 0 := by
  intro k
  by_cases hk : k % 8 = 5
  · simp [hk, theta_eq_of_mod_eq hk]
  · simp [hk, theta_eq_zero_of_mod_ne hk]

end OMA.A045831Proof

open OMA.A045831Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a045831.main :=
  main_proof
