import Target

-- Vertical dominoes in alternating halves of each four-row strip give equality.
def MValid (r c : ℕ) (packing : Finset (Finset (ℕ × ℕ))) : Prop :=
      (∀ domino ∈ packing, ∃ p q : ℕ × ℕ,
        domino = {p, q} ∧ p.1 < r ∧ p.2 < c ∧ q.1 < r ∧ q.2 < c ∧
          Nat.dist p.1 q.1 + Nat.dist p.2 q.2 = 1) ∧
      (∀ first ∈ packing, ∀ second ∈ packing, first ≠ second →
        ∀ p ∈ first, ∀ q ∈ second, 2 ≤ Nat.dist p.1 q.1 + Nat.dist p.2 q.2)

theorem mathar_lower (a c : ℕ) : ∃ P, MValid (4*a) c P ∧ P.card = a*c := by
  let row (i : ℕ × ℕ) := 4 * i.1 + 2 * (i.2 % 2)
  let d (i : ℕ × ℕ) : Finset (ℕ × ℕ) := {(row i, i.2), (row i + 1, i.2)}
  have cell (i : ℕ × ℕ) (p : ℕ × ℕ) (hp : p ∈ d i) :
      p.2 = i.2 ∧ row i ≤ p.1 ∧ p.1 ≤ row i + 1 := by
    simp only [d, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp
  have close (i j p q : ℕ × ℕ) (hp : p ∈ d i) (hq : q ∈ d j)
      (h : Nat.dist p.1 q.1 + Nat.dist p.2 q.2 < 2) : i = j := by
    obtain ⟨hpc, hpl, hpr⟩ := cell i p hp
    obtain ⟨hqc, hql, hqr⟩ := cell j q hq
    unfold Nat.dist at h
    dsimp only [row] at hpl hpr hql hqr
    apply Prod.ext <;> omega
  refine ⟨((Finset.range a) ×ˢ (Finset.range c)).image d, ⟨?_, ?_⟩, ?_⟩
  · intro domino hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_product.mp hi
    have hr := Finset.mem_range.mp hi₁
    have hc := Finset.mem_range.mp hi₂
    refine ⟨(row i, i.2), (row i + 1, i.2), rfl, ?_⟩
    dsimp only [row, Nat.dist]
    omega
  · intro first hf second hs hne p hp q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
    exact le_of_not_gt fun h => hne (congrArg d (close i j p q hp hq h))
  · have inj : Function.Injective d := by
      intro i j hij
      have hp : (row i, i.2) ∈ d i := by simp [d]
      exact close i j _ _ hp (hij ▸ hp) (by simp [Nat.dist])
    rw [Finset.card_image_of_injective _ inj, Finset.card_product,
      Finset.card_range, Finset.card_range]

-- Count occupied cells globally so that a domino can cross any block boundary.
def MCov (P : Finset (Finset (ℕ × ℕ))) := P.biUnion id

def MNear (p q : ℕ × ℕ) : Prop :=
  Nat.dist p.1 q.1 + Nat.dist p.2 q.2 = 1

theorem mNear_symm {p q : ℕ × ℕ} (h : MNear p q) : MNear q p := by
  unfold MNear at *
  rwa [Nat.dist_comm q.1, Nat.dist_comm q.2]

theorem mCover {r c : ℕ} {P : Finset (Finset (ℕ × ℕ))} (h : MValid r c P) :
    (MCov P).card = P.card * 2 ∧
      (∀ p ∈ MCov P, p.1 < r ∧ p.2 < c) ∧
      (∀ p ∈ MCov P, ∃! q, q ∈ MCov P ∧ MNear p q) := by
  have sep {A B} (a : A ∈ P) (b : B ∈ P) {p q} (u : p ∈ A) (v : q ∈ B)
      (t : Nat.dist p.1 q.1 + Nat.dist p.2 q.2 ≤ 1) : A = B := by
    by_contra ne
    have := h.2 A a B b ne p u q v
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold MCov
    rw [Finset.card_biUnion]
    · calc
        _ = ∑ _A ∈ P, (2 : ℕ) := by
          apply Finset.sum_congr rfl
          intro A ha
          obtain ⟨a,b,rfl,_,_,_,_,hab⟩ := h.1 A ha
          have ne : a ≠ b := by rintro rfl; simp [Nat.dist] at hab
          simp [ne]
        _ = _ := by simp
    · intro A ha B hb ne
      refine Finset.disjoint_left.mpr ?_
      intro p hp hp'
      exact ne (sep ha hb hp hp' (by simp [Nat.dist]))
  · intro p hp
    obtain ⟨A,ha,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨a,b,rfl,ai,aj,bi,bj,_⟩ := h.1 A ha
    simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> exact ⟨by assumption, by assumption⟩
  · intro p hp
    obtain ⟨A,ha,hp⟩ := Finset.mem_biUnion.mp hp
    have find : ∃ q, A = {p,q} ∧ MNear p q := by
      obtain ⟨a,b,rfl,_,_,_,_,hnear⟩ := h.1 A ha
      simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨b, rfl, hnear⟩
      · exact ⟨a, Finset.pair_comm _ _, mNear_symm hnear⟩
    obtain ⟨q,rfl,near⟩ := find
    refine ⟨q, ⟨Finset.mem_biUnion.mpr ⟨_,ha,by simp⟩,near⟩, ?_⟩
    rintro z ⟨hz, nz⟩
    obtain ⟨B,hb,hz⟩ := Finset.mem_biUnion.mp hz
    have eq := sep ha hb hp hz (le_of_eq nz)
    subst B
    simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hz
    exact hz.resolve_left (by rintro rfl; simp [MNear,Nat.dist] at nz)

def mark (U : Finset (ℕ × ℕ)) (i j : ℕ) : ℕ := if (i,j) ∈ U then 1 else 0

theorem mSum {r c : ℕ} {U : Finset (ℕ × ℕ)} (sub : ∀ p ∈ U, p.1 < r ∧ p.2 < c) :
    (∑ i ∈ Finset.range r, ∑ j ∈ Finset.range c, mark U i j) = U.card := by
  rw [← Finset.sum_product']
  unfold mark
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.mk.eta]
  exact ⟨fun h => h.2, fun hp => ⟨sub p hp,hp⟩⟩

theorem mNoFork {U : Finset (ℕ × ℕ)}
    (h : ∀ p ∈ U, ∃! q, q ∈ U ∧ MNear p q)
    (i j a b c d : ℕ) (ha : MNear (i,j) (a,b)) (hc : MNear (i,j) (c,d))
    (ne : (a,b) ≠ (c,d)) :
    mark U i j + mark U a b + mark U c d ≤ 2 := by
  unfold mark
  split_ifs with hp hq hr
  · exact (ne ((h _ hp).unique ⟨hq,ha⟩ ⟨hr,hc⟩)).elim
  all_goals decide

theorem mPartner {U : Finset (ℕ × ℕ)}
    (h : ∀ p ∈ U, ∃! q, q ∈ U ∧ MNear p q)
    (i j : ℕ) (hm : mark U (i+1) (j+1) = 1) :
    mark U i (j+1) + mark U (i+2) (j+1) +
    mark U (i+1) j + mark U (i+1) (j+2) = 1 := by
  have hc : (i+1,j+1) ∈ U := by simpa [mark] using hm
  obtain ⟨⟨a,b⟩, ⟨hab, dist⟩, hu⟩ := h _ hc
  have eq (x y : ℕ) (hn : MNear (i+1,j+1) (x,y)) :
      mark U x y = if x = a ∧ y = b then 1 else 0 := by
    have iff : (x,y) ∈ U ↔ x = a ∧ y = b := by
      constructor
      · intro xy
        exact Prod.mk.inj (hu _ ⟨xy,hn⟩)
      · rintro ⟨rfl,rfl⟩
        exact hab
    simp only [mark, iff]
  rw [eq i (j+1) (by simp [MNear,Nat.dist]),
      eq (i+2) (j+1) (by simp [MNear,Nat.dist]),
      eq (i+1) j (by simp [MNear,Nat.dist]),
      eq (i+1) (j+2) (by simp [MNear,Nat.dist])]
  simp only [MNear,Nat.dist] at dist
  split_ifs <;> omega

def MRule (f : ℕ → ℕ → ℕ) : Prop :=
  (∀ i j, f i j ≤ 1) ∧
  (∀ i j, f i j + f i (j+1) + f i (j+2) ≤ 2) ∧
  (∀ i j, f i j + f (i+1) j + f (i+2) j ≤ 2) ∧
  (∀ i j, f i j + f i (j+1) + f (i+1) j + f (i+1) (j+1) ≤ 2) ∧
  (∀ i j, f (i+1) (j+1) = 1 →
    f i (j+1) + f (i+2) (j+1) + f (i+1) j + f (i+1) (j+2) = 1)

theorem mRules {U : Finset (ℕ × ℕ)}
    (h : ∀ p ∈ U, ∃! q, q ∈ U ∧ MNear p q) : MRule (mark U) := by
  refine ⟨?_, ?_, ?_, ?_, mPartner h⟩
  · intro i j
    unfold mark
    split <;> decide
  · intro i j
    have := mNoFork h i (j+1) i j i (j+2)
      (by simp [MNear, Nat.dist]) (by simp [MNear, Nat.dist]) (by simp)
    omega
  · intro i j
    have := mNoFork h (i+1) j i j (i+2) j
      (by simp [MNear, Nat.dist]) (by simp [MNear, Nat.dist]) (by simp)
    omega
  · intro i j
    have tl := mNoFork h i j (i+1) j i (j+1)
      (by simp [MNear,Nat.dist]) (by simp [MNear,Nat.dist]) (by simp)
    have tr := mNoFork h i (j+1) i j (i+1) (j+1)
      (by simp [MNear,Nat.dist]) (by simp [MNear,Nat.dist]) (by simp)
    have bl := mNoFork h (i+1) j i j (i+1) (j+1)
      (by simp [MNear,Nat.dist]) (by simp [MNear,Nat.dist]) (by simp)
    have br := mNoFork h (i+1) (j+1) (i+1) j i (j+1)
      (by simp [MNear,Nat.dist]) (by simp [MNear,Nat.dist]) (by simp)
    omega

theorem mBlock (f : ℕ → ℕ → ℕ) (h : MRule f) (i j : ℕ) :
    (∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 3, f (i+a) (j+b)) ≤ 6 := by
  obtain ⟨cell, row, col, square, mate⟩ := h
  have row₀ := row i j
  have row₁ := row (i+1) j
  have row₂ := row (i+2) j
  have row₃ := row (i+3) j
  have tl := square i j
  have tr := square i (j+1)
  have bl := square (i+2) j
  have br := square (i+2) (j+1)
  have i11 : i+1+1 = i+2 := rfl
  have i12 : i+1+2 = i+3 := rfl
  have i21 : i+2+1 = i+3 := rfl
  have j11 : j+1+1 = j+2 := rfl
  simp only [i21, j11] at tr bl br
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero]
  -- Four occupied cells in a row pair force both middle cells to be empty.
  by_cases ht : 3 < f i j + f i (j+1) + f i (j+2) +
      (f (i+1) j + f (i+1) (j+1) + f (i+1) (j+2))
  · have left := col i j
    have right := col i (j+2)
    have mid := cell (i+2) (j+1)
    by_cases hm : f (i+2) (j+1) = 1
    · have link := mate (i+1) j hm
      simp only [i11, i12] at link
      omega
    · omega
  by_cases hb : 3 < f (i+2) j + f (i+2) (j+1) + f (i+2) (j+2) +
      (f (i+3) j + f (i+3) (j+1) + f (i+3) (j+2))
  · have left := col (i+1) j
    have right := col (i+1) (j+2)
    simp only [i11, i12] at left right
    have mid := cell (i+1) (j+1)
    by_cases hm : f (i+1) (j+1) = 1
    · have link := mate i j hm
      omega
    · omega
  · omega

theorem mTotal (f : ℕ → ℕ → ℕ)
    (h2 : ∀ i j, f i j + f i (j+1) + f (i+1) j + f (i+1) (j+1) ≤ 2)
    (h3 : ∀ i j, (∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 3, f (i+a) (j+b)) ≤ 6)
    (a c : ℕ) (hc : Odd c) (hc3 : 3 ≤ c) :
    (∑ i ∈ Finset.range (4*a), ∑ j ∈ Finset.range c, f i j) ≤ 2 * (a * c) := by
  have strip (i : ℕ) :
      (∑ s ∈ Finset.range 4, ∑ j ∈ Finset.range c, f (i+s) j) ≤ 2 * c := by
    have pair (j : ℕ) :
        (∑ s ∈ Finset.range 4, f (i+s) j) +
        (∑ s ∈ Finset.range 4, f (i+s) (j+1)) ≤ 4 := by
      have top := h2 i j
      have bottom := h2 (i+2) j
      rw [show i+2+1 = i+3 by omega] at bottom
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero]
      omega
    rw [Finset.sum_comm]
    obtain ⟨t, rfl⟩ := hc
    obtain ⟨k, rfl⟩ : ∃ k, t = k+1 := ⟨t-1, by omega⟩
    clear hc3
    induction k with
    | zero =>
      rw [Finset.sum_comm]
      change (∑ s ∈ Finset.range 4, ∑ j ∈ Finset.range 3, f (i+s) j) ≤ 6
      simpa only [Nat.zero_add] using h3 i 0
    | succ k ih =>
      rw [show 2 * (k.succ + 1) + 1 = 2 * (k+1) + 1 + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
      have step := pair (2 * (k+1) + 1)
      rw [show 2 * (k+1) + 1 + 1 = 2 * (k+1) + 2 by omega] at step
      omega
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ 4 a, Finset.sum_range_add, Nat.succ_mul a c, Nat.mul_add 2]
    exact Nat.add_le_add ih (strip (4*a))

theorem mUpper (a c : ℕ) (hc : Odd c) (hc3 : 3 ≤ c)
    (P : Finset (Finset (ℕ × ℕ))) (hp : MValid (4*a) c P) : P.card ≤ a*c := by
  obtain ⟨cards, bounds, unique⟩ := mCover hp
  have rule := mRules unique
  have total := mTotal (mark (MCov P)) rule.2.2.2.1 (mBlock _ rule) a c hc hc3
  rw [mSum bounds, cards] at total
  omega

theorem mSwap {r c : ℕ} {P : Finset (Finset (ℕ × ℕ))} (hp : MValid r c P) :
    ∃ Q, MValid c r Q ∧ Q.card = P.card := by
  let flip (A : Finset (ℕ × ℕ)) := A.image Prod.swap
  have inv : Function.Involutive flip := by
    intro A
    simp [flip, Finset.image_image, Function.comp_def]
  refine ⟨P.image flip, ⟨?_, ?_⟩, Finset.card_image_of_injective _ inv.injective⟩
  · intro A ha
    obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨p,q,rfl,pr,pc,qr,qc,dist⟩ := hp.1 B hb
    exact ⟨p.swap,q.swap,by simp [flip],pc,pr,qc,qr,by simpa [add_comm] using dist⟩
  · intro A ha B hb hn x hx y hy
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq',rfl⟩ := Finset.mem_image.mp hy
    simpa [add_comm] using hp.2 C hC D hD (fun e => hn (congrArg flip e)) p hp' q hq'

theorem wishpool_solution : wishpool_target_prop := by
  intro r c h
  change (∃ P, MValid r c P ∧ P.card = r*c/4) ∧
    (∀ P, MValid r c P → P.card ≤ r*c/4)
  rcases h with ⟨⟨a,rfl⟩,hc,hc3⟩ | ⟨⟨a,rfl⟩,hr,hr3⟩
  · rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    exact ⟨mathar_lower a c, mUpper a c hc hc3⟩
  · rw [Nat.mul_comm r, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    constructor
    · obtain ⟨P,hp,card⟩ := mathar_lower a r
      obtain ⟨Q,hq,eq⟩ := mSwap hp
      exact ⟨Q,hq,eq.trans card⟩
    · intro P hp
      obtain ⟨Q,hq,eq⟩ := mSwap hp
      rw [← eq]
      exact mUpper a r hr hr3 Q hq
