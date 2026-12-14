import Target

open SimpleGraph

def deleteVertices {n : ℕ} (G : SimpleGraph (Fin n)) (removed : Finset (Fin n)) :
    SimpleGraph {v : Fin n // v ∉ removed} := G.induce {v | v ∉ removed}

noncomputable def nCycleRootTransmission (n : ℕ) (v : Fin n) : ℕ :=
  ∑ w, (cycleGraph n).dist v w


private theorem certifiedDistances {V : Type*} (G : SimpleGraph V) [Nonempty V]
    (d : V → V → ℕ)
    (zero : ∀ u v, d u v = 0 ↔ u = v)
    (step : ∀ u v w, G.Adj u v → d u w ≤ d v w + 1)
    (descend : ∀ u w, u ≠ w → ∃ v, G.Adj u v ∧ d u w = d v w + 1) :
    G.Connected ∧ ∀ u w, G.dist u w = d u w := by
  have lower : ∀ {u v} (p : G.Walk u v) (w : V), d u w ≤ p.length + d v w := by
    intro u v p
    induction p with
    | nil => simp
    | @cons u v x edge tail ih =>
      intro w
      have h := step u v w edge
      have ht := ih w
      simp only [Walk.length_cons]
      omega
  have upper (u w : V) : ∃ p : G.Walk u w, p.length = d u w := by
    generalize he : d u w = n
    induction n generalizing u with
    | zero =>
      obtain rfl := (zero u w).mp he
      exact ⟨.nil, rfl⟩
    | succ n ih =>
      have hne : u ≠ w := by
        rintro rfl
        have := (zero u u).mpr rfl
        omega
      obtain ⟨v, edge, h⟩ := descend u w hne
      obtain ⟨p, hp⟩ := ih v (by omega)
      exact ⟨.cons edge p, by simp [hp]⟩
  have conn : G.Connected := ⟨fun u w => by
    obtain ⟨p, _⟩ := upper u w
    exact ⟨p⟩⟩
  refine ⟨conn, fun u w => le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := upper u w
    rw [← hp]
    exact G.dist_le p
  · obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist u w
    simpa [hp, (zero w w).mpr rfl] using lower p w

private def lineDistance {n : ℕ} (u v : Fin n) : ℕ :=
  max u.val v.val - min u.val v.val

theorem pathDistance_eq {n : ℕ} (hn : 0 < n) (u v : Fin n) :
    (pathGraph n).dist u v = lineDistance u v := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (certifiedDistances (pathGraph n) lineDistance ?_ ?_ ?_).2 u v
  · intro a b
    simp only [lineDistance, Fin.ext_iff]
    omega
  · intro a b c h
    rw [pathGraph_adj] at h
    simp only [lineDistance]
    omega
  · intro a c h
    have hnEq : a.val ≠ c.val := fun hEq => h (Fin.ext hEq)
    by_cases hlt : a.val < c.val
    · let b : Fin n := ⟨a.val + 1, by omega⟩
      refine ⟨b, pathGraph_adj.mpr (Or.inl rfl), ?_⟩
      change max a.val c.val - min a.val c.val =
        max (a.val+1) c.val - min (a.val+1) c.val + 1
      omega
    · let b : Fin n := ⟨a.val - 1, by omega⟩
      refine ⟨b, pathGraph_adj.mpr (Or.inr ?_), ?_⟩
      · change a.val - 1 + 1 = a.val
        omega
      · change max a.val c.val - min a.val c.val =
          max (a.val-1) c.val - min (a.val-1) c.val + 1
        omega

private def circleDistance {n : ℕ} (u v : Fin n) : ℕ :=
  min (lineDistance u v) (n - lineDistance u v)

private theorem cycleAdj {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔
    u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val + 1 = n) ∨ (v.val = 0 ∧ u.val + 1 = n) := by
  rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub]
  have hu := u.isLt
  have hv := v.isLt
  constructor
  · rintro (h|h)
    · by_cases huv : v.val ≤ u.val
      · rw [show n - v.val + u.val = n + (u.val - v.val) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (show u.val - v.val < n by omega)] at h
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
    · by_cases huv : u.val ≤ v.val
      · rw [show n - u.val + v.val = n + (v.val - u.val) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (show v.val - u.val < n by omega)] at h
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
  · intro h
    rcases h with h|h|h|h
    · right
      rw [show n - u.val + v.val = n + 1 by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    · left
      rw [show n - v.val + u.val = n + 1 by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    · left
      rw [show n - v.val + u.val = 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)
    · right
      rw [show n - u.val + v.val = 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)

theorem cycleDistance_eq {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).dist u v = circleDistance u v := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine (certifiedDistances (cycleGraph n) circleDistance ?_ ?_ ?_).2 u v
  · intro a b
    have ha := a.isLt
    have hb := b.isLt
    simp only [circleDistance, lineDistance, Fin.ext_iff]
    omega
  · intro a b c edge
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    rw [cycleAdj hn] at edge
    simp only [circleDistance, lineDistance]
    omega
  · intro a c hne
    have hval : a.val ≠ c.val := fun h => hne (Fin.ext h)
    have ha := a.isLt
    have hc := c.isLt
    by_cases hf : (c.val + n - a.val) % n ≤ (a.val + n - c.val) % n
    · by_cases hwrap : a.val + 1 = n
      · let b : Fin n := ⟨0, by omega⟩
        refine ⟨b, (cycleAdj hn _ _).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, hwrap⟩))), ?_⟩
        rw [show (c.val + n - a.val) % n = c.val + 1 by
          rw [show c.val + n - a.val = c.val + 1 by omega, Nat.mod_eq_of_lt (by omega)],
          show (a.val + n - c.val) % n = a.val - c.val by
          rw [show a.val + n - c.val = n + (a.val - c.val) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]] at hf
        change min (max a.val c.val - min a.val c.val) (n - (max a.val c.val - min a.val c.val)) =
          min (max 0 c.val - min 0 c.val) (n - (max 0 c.val - min 0 c.val)) + 1
        omega
      · let b : Fin n := ⟨a.val+1, by omega⟩
        refine ⟨b, (cycleAdj hn _ _).mpr (Or.inl rfl), ?_⟩
        change min (max a.val c.val - min a.val c.val) (n - (max a.val c.val - min a.val c.val)) =
          min (max (a.val+1) c.val - min (a.val+1) c.val)
            (n - (max (a.val+1) c.val - min (a.val+1) c.val)) + 1
        by_cases hac : a.val < c.val
        · rw [show c.val + n - a.val = n + (c.val-a.val) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (show c.val-a.val < n by omega),
            Nat.mod_eq_of_lt (show a.val+n-c.val < n by omega)] at hf
          omega
        · rw [show a.val + n - c.val = n + (a.val-c.val) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (show a.val-c.val < n by omega),
            Nat.mod_eq_of_lt (show c.val+n-a.val < n by omega)] at hf
          omega
    · by_cases hwrap : a.val = 0
      · let b : Fin n := ⟨n-1, by omega⟩
        refine ⟨b, (cycleAdj hn _ _).mpr (Or.inr (Or.inr (Or.inl ⟨hwrap, by change n-1+1=n; omega⟩))), ?_⟩
        rw [show c.val + n - a.val = n + c.val by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (show a.val+n-c.val < n by omega)] at hf
        change min (max a.val c.val - min a.val c.val) (n - (max a.val c.val - min a.val c.val)) =
          min (max (n-1) c.val - min (n-1) c.val)
            (n - (max (n-1) c.val - min (n-1) c.val)) + 1
        omega
      · let b : Fin n := ⟨a.val-1, by omega⟩
        refine ⟨b, (cycleAdj hn _ _).mpr (Or.inr (Or.inl ?_)), ?_⟩
        · change a.val-1+1 = a.val
          omega
        · change min (max a.val c.val - min a.val c.val) (n - (max a.val c.val - min a.val c.val)) =
            min (max (a.val-1) c.val - min (a.val-1) c.val)
              (n - (max (a.val-1) c.val - min (a.val-1) c.val)) + 1
          by_cases hac : a.val < c.val
          · rw [show c.val + n - a.val = n + (c.val-a.val) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (show c.val-a.val < n by omega),
              Nat.mod_eq_of_lt (show a.val+n-c.val < n by omega)] at hf
            omega
          · rw [show a.val + n - c.val = n + (a.val-c.val) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (show a.val-c.val < n by omega),
              Nat.mod_eq_of_lt (show c.val+n-a.val < n by omega)] at hf
            omega

private def deletionLabel {n : ℕ} (gone : Fin n) (i : Fin (n-1)) : Fin n :=
  ⟨if gone.val + 1 + i.val < n then gone.val + 1 + i.val
    else gone.val + 1 + i.val - n, by
    have hg := gone.isLt
    have hi := i.isLt
    split <;> omega⟩

private theorem deletionLabel_ne {n : ℕ} (gone : Fin n) (i : Fin (n-1)) :
    deletionLabel gone i ≠ gone := by
  intro h
  have he := congrArg Fin.val h
  have hg := gone.isLt
  have hi := i.isLt
  simp only [deletionLabel] at he
  split at he <;> omega

private def deletionEmbedding {n : ℕ} (gone : Fin n) (i : Fin (n-1)) :
    {v : Fin n // v ∉ ({gone} : Finset (Fin n))} :=
  ⟨deletionLabel gone i, by simpa using deletionLabel_ne gone i⟩

private theorem deletionEmbedding_bijective {n : ℕ} (gone : Fin n) :
    Function.Bijective (deletionEmbedding gone) := by
  have hg := gone.isLt
  constructor
  · intro i j h
    have he := congrArg (fun x => (Subtype.val x).val) h
    have hi := i.isLt
    have hj := j.isLt
    simp only [deletionEmbedding, deletionLabel] at he
    apply Fin.ext
    split at he <;> split at he <;> omega
  · intro v
    have hv := v.val.isLt
    have hne : v.val.val ≠ gone.val := fun h => v.property (by simpa using Fin.ext h)
    by_cases h : gone.val < v.val.val
    · refine ⟨⟨v.val.val - (gone.val+1), by omega⟩, Subtype.ext (Fin.ext ?_)⟩
      simp only [deletionEmbedding, deletionLabel]
      split <;> omega
    · refine ⟨⟨n + v.val.val - (gone.val+1), by omega⟩, Subtype.ext (Fin.ext ?_)⟩
      simp only [deletionEmbedding, deletionLabel]
      split <;> omega

noncomputable def pathDeletionIso {n : ℕ} (hn : 4 ≤ n) (gone : Fin n) :
    pathGraph (n-1) ≃g deleteVertices (cycleGraph n) {gone} where
  toEquiv := Equiv.ofBijective (deletionEmbedding gone) (deletionEmbedding_bijective gone)
  map_rel_iff' := by
    intro i j
    change (cycleGraph n).Adj (deletionLabel gone i) (deletionLabel gone j) ↔
      (pathGraph (n-1)).Adj i j
    rw [cycleAdj (by omega), pathGraph_adj]
    have hi := i.isLt
    have hj := j.isLt
    have hg := gone.isLt
    simp only [deletionLabel]
    split <;> split <;> omega

theorem deletionDistance_to_cut {n : ℕ} (hn : 4 ≤ n) (gone : Fin n) (i : Fin (n-1)) :
    (cycleGraph n).dist ((pathDeletionIso hn gone) i).val gone =
      min (i.val + 1) (n - (i.val + 1)) := by
  change (cycleGraph n).dist (deletionLabel gone i) gone = _
  rw [cycleDistance_eq (by omega)]
  have hi := i.isLt
  have hg := gone.isLt
  simp only [circleDistance, lineDistance, deletionLabel]
  split <;> omega

private theorem sumCycleLabels (k : ℕ) (hk : 0 < k) :
    (∑ i ∈ Finset.range (2*k-1), min (i+1) (2*k-(i+1))) = k^2 := by
  have hsplit : 2*k-1 = k+(k-1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hleft : (∑ i ∈ Finset.range k, min (i+1) (2*k-(i+1))) =
      ∑ i ∈ Finset.range k, (i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    omega
  have hright : (∑ i ∈ Finset.range (k-1), min (k+i+1) (2*k-(k+i+1))) =
      ∑ i ∈ Finset.range (k-1), (i+1) := by
    rw [← Finset.sum_range_reflect (fun i : ℕ => i+1) (k-1)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    omega
  rw [hleft, hright]
  have replaceSum (m : ℕ) : (∑ i ∈ Finset.range m, (i+1)) =
      ∑ i ∈ Finset.range (m+1), i := by
    rw [show m+1 = 1+m by omega, Finset.sum_range_add]
    simp [Nat.add_comm]
  rw [replaceSum k, replaceSum (k-1), show k-1+1 = k by omega]
  have h1 := Finset.sum_range_id_mul_two (k+1)
  have h2 := Finset.sum_range_id_mul_two k
  have hpoly : (k+1) * k + k * (k-1) = 2*k^2 := by
    obtain ⟨r, rfl⟩ : ∃ r, k = r+1 := ⟨k-1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  rw [Nat.add_sub_cancel] at h1
  omega

private theorem cycleRootSum (k : ℕ) (hk : 2 ≤ k) (root : Fin (2*k)) :
    nCycleRootTransmission (2*k) root = k^2 := by
  have hn : 4 ≤ 2*k := by omega
  let e := (pathDeletionIso hn root).toEquiv
  have hsum : (∑ i : Fin (2*k-1), (cycleGraph (2*k)).dist (e i).val root) =
      ∑ w : {v : Fin (2*k) // v ∉ ({root} : Finset (Fin (2*k)))},
        (cycleGraph (2*k)).dist w.val root :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  have hmissing :
      (∑ w : Fin (2*k), (cycleGraph (2*k)).dist w root) =
        ∑ w : {v : Fin (2*k) // v ∉ ({root} : Finset (Fin (2*k)))},
          (cycleGraph (2*k)).dist w.val root := by
    let equiv : Option {v : Fin (2*k) // v ∉ ({root} : Finset (Fin (2*k)))} ≃ Fin (2*k) :=
      (Equiv.optionCongr (Equiv.subtypeEquivRight fun _ => Finset.mem_singleton.not)).trans
        (Equiv.optionSubtypeNe root)
    have hs := Fintype.sum_equiv equiv
      (fun w => (cycleGraph (2*k)).dist (equiv w) root)
      (fun w => (cycleGraph (2*k)).dist w root) (fun _ => rfl)
    rw [← hs, Fintype.sum_option]
    simp [equiv]
  unfold nCycleRootTransmission
  simp_rw [SimpleGraph.dist_comm (u := root)]
  rw [hmissing, ← hsum]
  change (∑ i : Fin (2*k-1), (cycleGraph (2*k)).dist ((pathDeletionIso hn root) i).val root) = _
  simp_rw [deletionDistance_to_cut hn]
  rw [Fin.sum_univ_eq_sum_range (fun i => min (i+1) (2*k-(i+1)))]
  exact sumCycleLabels k (by omega)

open SimpleGraph
open scoped Sym2

private def leaf {k n r : ℕ} (j : Fin r) : BouquetVertex k n r := some (Sum.inr j)

theorem bouquetEdge {k n r : ℕ} (a b : BouquetVertex k n r) :
    (bouquet (k := k) (n := n) (r := r)).Adj a b ↔ a ≠ b ∧
      ((∃ (branch : Fin k) (x y : Fin n), (cycleGraph n).Adj x y ∧
        a = bouquetAt branch x ∧ b = bouquetAt branch y) ∨
        ∃ j : Fin r, (a = none ∧ b = leaf j) ∨ (a = leaf j ∧ b = none)) := by
  rw [bouquet, fromEdgeSet_adj]
  change
    ((∃ (branch : Fin k) (x y : Fin n), (cycleGraph n).Adj x y ∧
      s(a,b) = s(bouquetAt branch x,bouquetAt branch y)) ∨
      ∃ j : Fin r, s(a,b) = s(none,leaf j)) ∧ a ≠ b ↔ _
  simp only [Sym2.eq_iff]
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨hn, ?_⟩
    rcases h with ⟨branch, x, y, hxy, h|h⟩ | ⟨j, h⟩
    · exact Or.inl ⟨branch, x, y, hxy, h⟩
    · exact Or.inl ⟨branch, y, x, hxy.symm, h⟩
    · exact Or.inr ⟨j, h⟩
  · rintro ⟨hn, h⟩
    refine ⟨?_, hn⟩
    rcases h with ⟨branch, x, y, hxy, h⟩ | ⟨j, h⟩
    · exact Or.inl ⟨branch, x, y, hxy, Or.inl h⟩
    · exact Or.inr ⟨j, h⟩

theorem bouquetAt_injective {k n r : ℕ} (branch : Fin k) :
    Function.Injective (bouquetAt (r := r) (n := n) branch) := by
  intro x y h
  simp only [bouquetAt] at h
  split at h <;> split at h
  · apply Fin.ext
    omega
  · cases h
  · cases h
  · simp only [Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at h
    have he := congrArg Fin.val h
    change x.val - 1 = y.val - 1 at he
    apply Fin.ext
    omega

def bouquetCycleHom {k n r : ℕ} (branch : Fin k) :
    cycleGraph n →g bouquet (k := k) (n := n) (r := r) where
  toFun := bouquetAt branch
  map_rel' := by
    intro x y edge
    apply (bouquetEdge _ _).mpr
    exact ⟨fun h => edge.ne (bouquetAt_injective branch h), Or.inl ⟨branch,x,y,edge,rfl,rfl⟩⟩

private def projectBranch {k n r : ℕ} (hn : 0 < n) (branch : Fin k) :
    BouquetVertex k n r → Fin n
  | some (Sum.inl (j,i)) =>
      if j = branch then ⟨i.val+1, by have := i.isLt; omega⟩ else ⟨0,hn⟩
  | _ => ⟨0,hn⟩

private theorem projectBranch_at {k n r : ℕ} (hn : 0 < n) (branch j : Fin k) (x : Fin n) :
    projectBranch hn branch (bouquetAt (r := r) j x) =
      if j = branch then x else ⟨0,hn⟩ := by
  by_cases hx : x.val = 0
  · have hzero : x = ⟨0,hn⟩ := Fin.ext hx
    simp [bouquetAt, projectBranch, hzero]
  · by_cases hj : j = branch
    · simp only [bouquetAt, dite_eq_right hx, projectBranch, ite_eq_left hj]
      apply Fin.ext
      change x.val - 1 + 1 = x.val
      omega
    · simp [bouquetAt, projectBranch, hx, hj]

private theorem projectBranch_edge {k n r : ℕ} (hn : 0 < n) (branch : Fin k)
    {a b : BouquetVertex k n r} (edge : (bouquet (k := k) (n := n) (r := r)).Adj a b) :
    (cycleGraph n).Adj (projectBranch hn branch a) (projectBranch hn branch b) ∨
      projectBranch hn branch a = projectBranch hn branch b := by
  rcases (bouquetEdge a b).mp edge with ⟨_, ⟨j,x,y,hxy,rfl,rfl⟩ | ⟨j,h|h⟩⟩
  · simp only [projectBranch_at]
    by_cases hj : j = branch
    · exact Or.inl (by simpa [hj] using hxy)
    · simp [hj]
  · rcases h with ⟨rfl,rfl⟩
    exact Or.inr rfl
  · rcases h with ⟨rfl,rfl⟩
    exact Or.inr rfl

private theorem projectBranch_walk {k n r : ℕ} (hn : 0 < n) (branch : Fin k)
    {a b : BouquetVertex k n r}
    (walk : (bouquet (k := k) (n := n) (r := r)).Walk a b) :
    ∃ p : (cycleGraph n).Walk (projectBranch hn branch a) (projectBranch hn branch b),
      p.length ≤ walk.length := by
  induction walk with
  | nil => exact ⟨.nil, le_rfl⟩
  | @cons a b c h _ ih =>
    obtain ⟨p,hp⟩ := ih
    rcases projectBranch_edge hn branch h with hnext | heq
    · exact ⟨.cons hnext p, Nat.succ_le_succ hp⟩
    · exact ⟨p.copy heq.symm rfl, by simpa [Walk.length_copy] using (hp.trans (Nat.le_succ _))⟩

theorem sameBranchDist {k n r : ℕ} (hn : 0 < n) (branch : Fin k) (x y : Fin n) :
    (bouquet (k := k) (n := n) (r := r)).dist (bouquetAt branch x) (bouquetAt branch y) =
      (cycleGraph n).dist x y := by
  have cr : (cycleGraph n).Reachable x y := preconnected_cycleGraph x y
  obtain ⟨p,hp⟩ := cr.exists_walk_length_eq_dist
  let walk := p.map (bouquetCycleHom (r := r) branch)
  have hr : (bouquet (k := k) (n := n) (r := r)).Reachable (bouquetAt branch x) (bouquetAt branch y) :=
    ⟨walk⟩
  obtain ⟨q,hq⟩ := hr.exists_walk_length_eq_dist
  obtain ⟨u,hu⟩ := projectBranch_walk hn branch q
  apply le_antisymm
  · simpa [walk, hp, bouquetCycleHom] using (bouquet.dist_le walk)
  · have hl := ((cycleGraph n).dist_le u).trans (hu.trans_eq hq)
    simpa [projectBranch_at] using hl

private theorem bouquetAt_zero {k n r : ℕ} (hn : 0 < n) (j : Fin k) :
    bouquetAt (r := r) j (⟨0, hn⟩ : Fin n) = none := by
  simp [bouquetAt]

private theorem bouquetAt_eq_hub {k n r : ℕ} (j : Fin k) (x : Fin n) :
    bouquetAt (r := r) j x = none ↔ x.val = 0 := by
  by_cases h : x.val = 0 <;> simp [bouquetAt, h]

private def onBranch {k n r : ℕ} (j : Fin k) (v : BouquetVertex k n r) : Prop :=
  ∃ i : Fin (n-1), v = some (Sum.inl (j,i))

private theorem at_onBranch {k n r : ℕ} (j : Fin k) (x : Fin n)
    (hx : x.val ≠ 0) : onBranch j (bouquetAt (r := r) j x) := by
  exact ⟨⟨x.val-1, by have := x.isLt; omega⟩, by simp [bouquetAt, hx]⟩

private theorem branch_of_at {k n r : ℕ} {j j' : Fin k} {x : Fin n}
    (h : onBranch j (bouquetAt (r := r) j' x)) : j = j' := by
  obtain ⟨i,hi⟩ := h
  by_cases hx : x.val = 0
  · simp [bouquetAt, hx] at hi
  · simp only [bouquetAt, dite_eq_right hx, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq] at hi
    exact hi.1.symm

private theorem branch_exit {k n r : ℕ} {j : Fin k} {a b : BouquetVertex k n r}
    (ha : onBranch j a) (hb : ¬onBranch j b) (edge : bouquet.Adj a b) : b = none := by
  rcases (bouquetEdge a b).mp edge with ⟨_, ⟨j',x,y,_,rfl,rfl⟩ | ⟨leafIndex,h|h⟩⟩
  · obtain rfl := branch_of_at ha
    by_contra hn
    exact hb (at_onBranch _ _ (fun hy => hn ((bouquetAt_eq_hub _ _).mpr hy)))
  · obtain ⟨rfl,_⟩ := h
    obtain ⟨i,hi⟩ := ha
    cases hi
  · exact h.2

private theorem walk_splits_at_hub {k n r : ℕ} {j : Fin k} {a b : BouquetVertex k n r}
    (p : bouquet.Walk a b) (ha : onBranch j a) (hb : ¬onBranch j b) :
    ∃ q : (bouquet (k := k) (n := n) (r := r)).Walk a none,
      ∃ w : bouquet.Walk none b, q.length + w.length = p.length := by
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons a c b edge tail ih =>
    by_cases hc : onBranch j c
    · obtain ⟨q,w,hw⟩ := ih hc hb
      exact ⟨.cons edge q, w, by simp only [Walk.length_cons]; omega⟩
    · obtain rfl := branch_exit ha hc edge
      exact ⟨edge.toWalk, tail, by simp [Nat.add_comm]⟩

theorem differentBranchDist {k n r : ℕ} (hn : 0 < n) (j j' : Fin k) (hjj : j ≠ j')
    (x y : Fin n) (hx : x.val ≠ 0) :
    (bouquet (k := k) (n := n) (r := r)).dist (bouquetAt j x) (bouquetAt j' y) =
      (cycleGraph n).dist x ⟨0, hn⟩ + (cycleGraph n).dist ⟨0, hn⟩ y := by
  let z : Fin n := ⟨0,hn⟩
  obtain ⟨a, ha⟩ := (preconnected_cycleGraph (n := n) x z).exists_walk_length_eq_dist
  obtain ⟨b, hb⟩ := (preconnected_cycleGraph (n := n) z y).exists_walk_length_eq_dist
  have haHub : (bouquetCycleHom (r := r) j) z = none := bouquetAt_zero hn j
  have hbHub : (bouquetCycleHom (r := r) j') z = none := bouquetAt_zero hn j'
  let pa := (a.map (bouquetCycleHom (r := r) j)).copy rfl haHub
  let pb := (b.map (bouquetCycleHom (r := r) j')).copy hbHub rfl
  have reach : (bouquet (k := k) (n := n) (r := r)).Reachable (bouquetAt j x) (bouquetAt j' y) :=
    ⟨pa.append pb⟩
  obtain ⟨p,hp⟩ := reach.exists_walk_length_eq_dist
  obtain ⟨q,w,hw⟩ := walk_splits_at_hub p (at_onBranch j x hx)
    (fun hy => hjj (branch_of_at hy))
  apply le_antisymm
  · have hlenA : pa.length = a.length := by
      exact (Walk.length_copy _ _ _).trans (Walk.length_map _ _)
    have hlenB : pb.length = b.length := by
      exact (Walk.length_copy _ _ _).trans (Walk.length_map _ _)
    have bound := (bouquet (k := k) (n := n) (r := r)).dist_le (pa.append pb)
    rw [Walk.length_append, hlenA, hlenB, ha, hb] at bound
    exact bound
  · have h1 := (bouquet (k := k) (n := n) (r := r)).dist_le q
    have h2 := (bouquet (k := k) (n := n) (r := r)).dist_le w
    have hd1 : (bouquet (k := k) (n := n) (r := r)).dist (bouquetAt j x) none =
        (cycleGraph n).dist x z := by
      simpa only [z, bouquetAt_zero hn] using sameBranchDist (r := r) hn j x z
    have hd2 : (bouquet (k := k) (n := n) (r := r)).dist none (bouquetAt j' y) =
        (cycleGraph n).dist z y := by
      simpa only [z, bouquetAt_zero hn] using sameBranchDist (r := r) hn j' z y
    rw [hd1] at h1
    rw [hd2] at h2
    change (cycleGraph n).dist x z + (cycleGraph n).dist z y ≤ _
    omega

theorem hub_adj_leaf {k n r : ℕ} (j : Fin r) :
    (bouquet (k := k) (n := n) (r := r)).Adj none (leaf j) :=
  (bouquetEdge _ _).mpr ⟨by simp [leaf], Or.inr ⟨j, Or.inl ⟨rfl,rfl⟩⟩⟩

private theorem bouquetAt_ne_leaf {k n r : ℕ} (j : Fin k) (x : Fin n) (l : Fin r) :
    bouquetAt j x ≠ leaf l := by
  by_cases hx : x.val = 0 <;> simp [bouquetAt, leaf, hx]

theorem leaf_neighbor {k n r : ℕ} (l : Fin r) {v : BouquetVertex k n r}
    (h : bouquet.Adj (leaf l) v) : v = none := by
  rcases (bouquetEdge _ _).mp h with ⟨_, ⟨j,x,y,_,hx,_⟩ | ⟨j,h|h⟩⟩
  · exact False.elim (bouquetAt_ne_leaf j x l hx.symm)
  · simp [leaf] at h
  · exact h.2

theorem leafDist {k n r : ℕ} (l : Fin r) (v : BouquetVertex k n r)
    (hv : leaf l ≠ v) (hr : (bouquet (k := k) (n := n) (r := r)).Reachable none v) :
    (bouquet (k := k) (n := n) (r := r)).dist (leaf l) v = 1 + bouquet.dist none v := by
  obtain ⟨tail, ht⟩ := hr.exists_walk_length_eq_dist
  let edge : bouquet.Adj (leaf l) (none : BouquetVertex k n r) := (hub_adj_leaf l).symm
  let p := Walk.cons edge tail
  obtain ⟨w,hw⟩ := (show (bouquet (k := k) (n := n) (r := r)).Reachable (leaf l) v from ⟨p⟩).exists_walk_length_eq_dist
  apply le_antisymm
  · have hb := (bouquet (k := k) (n := n) (r := r)).dist_le p
    simpa [p, ht, Nat.add_comm] using hb
  · cases w with
    | nil => exact False.elim (hv rfl)
    | cons h rest =>
      obtain rfl := leaf_neighbor l h
      have hb := (bouquet (k := k) (n := n) (r := r)).dist_le rest
      simp only [Walk.length_cons] at hw
      omega

private theorem bouquetAt_succ {k m r : ℕ} (j : Fin k) (i : Fin m) :
    bouquetAt (r := r) j i.succ = (some (Sum.inl (j, Fin.cast (by omega) i)) :
      BouquetVertex k (m+1) r) := by
  simp [bouquetAt]

private theorem hub_reaches_branch {k n r : ℕ} (hn : 0 < n) (j : Fin k) (x : Fin n) :
    (bouquet (k := k) (n := n) (r := r)).Reachable none (bouquetAt j x) := by
  let z : Fin n := ⟨0,hn⟩
  obtain ⟨p⟩ := preconnected_cycleGraph (n := n) z x
  have h : (bouquetCycleHom (r := r) j) z = none := bouquetAt_zero hn j
  exact ⟨(p.map (bouquetCycleHom (r := r) j)).copy h rfl⟩

private theorem hub_leaf_dist {k n r : ℕ} (j : Fin r) :
    (bouquet (k := k) (n := n) (r := r)).dist none (leaf j) = 1 :=
  (dist_eq_one_iff_adj).mpr (hub_adj_leaf j)

private theorem leaf_leaf_dist {k n r : ℕ} (a b : Fin r) :
    (bouquet (k := k) (n := n) (r := r)).dist (leaf a) (leaf b) = if a = b then 0 else 2 := by
  by_cases h : a = b
  · simp [h]
  · rw [ite_eq_right h, leafDist a _ (by simpa [leaf] using h) ⟨(hub_adj_leaf b).toWalk⟩,
      hub_leaf_dist]

private theorem leaf_branch_dist {k n r : ℕ} (hn : 0 < n) (l : Fin r) (j : Fin k) (i : Fin n) :
    (bouquet (k := k) (n := n) (r := r)).dist (leaf l) (bouquetAt j i) =
      1 + (cycleGraph n).dist ⟨0,hn⟩ i := by
  rw [leafDist l _ (bouquetAt_ne_leaf j i l).symm (hub_reaches_branch hn j i)]
  congr 1
  simpa only [bouquetAt_zero hn j] using sameBranchDist (r := r) hn j ⟨0,hn⟩ i

private theorem sum_if_equal {n : ℕ} (a : Fin n) (x y : ℕ) :
    (∑ i : Fin n, if a = i then x else y) = x + (n-1)*y := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ a]
  simp only [ite_true]
  have hcard : Fintype.card {b : Fin n // b ≠ a} + 1 = n := by
    simpa [Nat.add_comm] using Fintype.card_congr (Equiv.optionSubtypeNe a)
  have hne (b : {b : Fin n // b ≠ a}) : a ≠ b.val := b.property.symm
  simp [hne, show Fintype.card {b : Fin n // b ≠ a} = n-1 by omega]

private theorem sum_bouquet {k m r : ℕ} (f : BouquetVertex k (m+1) r → ℕ) :
    (∑ v, f v) = f none + (∑ j : Fin k, ∑ i : Fin m, f (bouquetAt j i.succ)) +
      ∑ l : Fin r, f (leaf l) := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [bouquetAt_succ, leaf]
  ac_rfl

private theorem sum_succ_hub {m s : ℕ}
    (hs : ∀ i : Fin (m+1), ∑ v : Fin (m+1), (cycleGraph (m+1)).dist i v = s) :
    (∑ i : Fin m, (cycleGraph (m+1)).dist 0 i.succ) = s := by
  simpa [Fin.sum_univ_succ] using hs 0

theorem bouquetWienerFromTransmission (k m r s : ℕ)
    (hs : ∀ i : Fin (m+1), ∑ v : Fin (m+1), (cycleGraph (m+1)).dist i v = s) :
    doubledWiener (bouquet (k := k) (n := m+1) (r := r)) =
      k*(m+1)*s + 2*k*(k-1)*m*s + 2*r + 2*r*k*(s+m) + 2*r*(r-1) := by
  let G := bouquet (k := k) (n := m+1) (r := r)
  let C := cycleGraph (m+1)
  let z : Fin (m+1) := 0
  let b (j : Fin k) (i : Fin m) : BouquetVertex k (m+1) r := bouquetAt j i.succ
  let d (i : Fin m) := C.dist z i.succ
  have hn : 0 < m+1 := Nat.succ_pos m
  have hz : (⟨0,hn⟩ : Fin (m+1)) = z := rfl
  have hb (j : Fin k) (i : Fin m) : bouquetAt (r := r) j i.succ = b j i := rfl
  have H : ∑ i : Fin m, d i = s := sum_succ_hub hs
  have hHub (j : Fin k) (i : Fin m) : G.dist none (b j i) = d i := by
    have h := sameBranchDist (r := r) hn j ⟨0,hn⟩ i.succ
    rw [bouquetAt_zero hn j, hz] at h
    exact h
  have hHub' (j : Fin k) (i : Fin m) : G.dist (b j i) none = d i := by
    rw [SimpleGraph.dist_comm, hHub]
  have hLeaf (l : Fin r) (j : Fin k) (i : Fin m) : G.dist (leaf l) (b j i) = 1 + d i := by
    simpa only [hz] using leaf_branch_dist hn l j i.succ
  have hLeaf' (l : Fin r) (j : Fin k) (i : Fin m) : G.dist (b j i) (leaf l) = 1 + d i := by
    rw [SimpleGraph.dist_comm, hLeaf]
  have hHubLeaf (l : Fin r) : G.dist none (leaf l) = 1 := hub_leaf_dist l
  have hLeaves (l l' : Fin r) : G.dist (leaf l) (leaf l') = if l = l' then 0 else 2 := leaf_leaf_dist l l'
  have hLeafHub (l : Fin r) : G.dist (leaf l) none = 1 := by
    rw [SimpleGraph.dist_comm]
    exact hub_leaf_dist l
  have hBranch (j : Fin k) (i : Fin m) (l : Fin k) :
      (∑ q : Fin m, G.dist (b j i) (b l q)) =
        if j = l then (∑ q : Fin m, C.dist i.succ q.succ) else m*d i + s := by
    by_cases hj : j = l
    · subst l
      rw [ite_eq_left rfl]
      apply Finset.sum_congr rfl
      intro q _
      exact sameBranchDist hn j i.succ q.succ
    · rw [ite_eq_right hj]
      have he (q : Fin m) : G.dist (b j i) (b l q) = d i + d q := by
        rw [differentBranchDist hn j l hj i.succ q.succ (by simp), hz, SimpleGraph.dist_comm (u := i.succ)]
      simp_rw [he, Finset.sum_add_distrib, H]
      simp
  have hSame (i : Fin m) : d i + ∑ q : Fin m, C.dist i.succ q.succ = s := by
    have h := hs i.succ
    rw [Fin.sum_univ_succ] at h
    rw [SimpleGraph.dist_comm (u := i.succ) (v := 0)] at h
    exact h
  have totalHub : (∑ v, G.dist none v) = k*s + r := by
    rw [sum_bouquet]
    simp_rw [hb, hHub, hHubLeaf, H]
    simp
  have totalBranch (j : Fin k) (i : Fin m) : (∑ v, G.dist (b j i) v) =
      s + (k-1)*(m*d i + s) + r*(1+d i) := by
    rw [sum_bouquet, hHub']
    simp_rw [hb, hBranch, hLeaf']
    rw [sum_if_equal]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
    rw [← Nat.add_assoc, hSame]
  have totalLeaf (l : Fin r) : (∑ v, G.dist (leaf l) v) =
      1 + k*(m+s) + (r-1)*2 := by
    rw [sum_bouquet, hLeafHub]
    simp_rw [hb, hLeaf, hLeaves]
    rw [sum_if_equal]
    simp [Finset.sum_add_distrib, H]
  change (∑ v, ∑ w, G.dist v w) = _
  rw [sum_bouquet, totalHub]
  simp_rw [hb, totalBranch, totalLeaf]
  have hsums :
      (∑ i : Fin m, (s + (k-1)*(m*d i + s) + r*(1+d i))) =
        m*s + (k-1)*(m*s + m*s) + r*(m+s) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, H]
  simp_rw [hsums]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  ring
theorem bouquetPolynomialFromCounts (t : ℕ) (ht : 0 < t) :
    let n : ℤ := soltesGeneratedN t
    let k : ℤ := soltesGeneratedK t
    let r : ℤ := soltesGeneratedR t
    let s : ℤ := (9 * (t : ℤ)^2)^2
    k*n*s + 2*k*(k-1)*(n-1)*s + 2*r + 2*r*k*(s+n-1) + 2*r*(r-1) =
      2 * originalWiener t := by
  have hp : 1 ≤ 3 * t^2 := by
    have := Nat.one_le_pow 2 t ht
    omega
  simp only [soltesGeneratedN, soltesGeneratedK, soltesGeneratedR, originalWiener]
  push_cast [Nat.cast_sub hp]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  intro t ht
  let q := 9*t^2
  let n := soltesGeneratedN t
  let k := soltesGeneratedK t
  let r := soltesGeneratedR t
  have hp := Nat.one_le_pow 2 t ht
  have hq : 2 ≤ q := by dsimp [q]; omega
  have hn : n = 2*q := by dsimp [n, q, soltesGeneratedN]; ring
  have hn' : n-1+1 = n := by omega
  have hs : ∀ u : Fin (n-1+1), (∑ v, (cycleGraph (n-1+1)).dist u v) = q^2 := by
    rw [hn', hn]
    exact cycleRootSum q hq
  have hW := bouquetWienerFromTransmission k (n-1) r (q^2) hs
  rw [hn'] at hW
  have hk : 1 ≤ k := by dsimp [k, soltesGeneratedK]; omega
  have hr : 1 ≤ r := by dsimp [r, soltesGeneratedR]; omega
  change (doubledWiener (bouquet (k := k) (n := n) (r := r)) : ℤ) = _
  rw [hW]
  have hN : 1 ≤ n := by omega
  push_cast [Nat.cast_sub hk, Nat.cast_sub hr, Nat.cast_sub hN]
  simpa only [← Int.add_sub_assoc, q, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, n, k, r] using
    bouquetPolynomialFromCounts t ht
