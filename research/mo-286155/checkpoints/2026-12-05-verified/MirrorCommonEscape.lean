import ObtuseGeneralHorizontalProbe

namespace OMA.S_mo_286155.MirrorCommonEscape

open MirrorTipConventions MirrorEndpointEvents MirrorWordAvoidance

/-- One slope can avoid the exceptional lists of countably many configurations.
It can also avoid the unfolded tips of a separate limit configuration. -/
theorem common_escape_of_exception_lists {n : ℕ}
    (configs : ℕ → Fin n → Mirror) (sources : ℕ → Point)
    (limit : Fin n → Mirror) (source : Point) (exceptions : ℕ → ℕ → List ℝ)
    {h lo hi : ℝ} (axis : h≠0) (width : lo<hi)
    (openEscape : ∀ i u, (∀ k, u∉exceptions i k) →
      Escapes (configs i) ⟨sources i,(h,h*u)⟩) :
    ∃ u, lo<u ∧ u<hi ∧ (∀ k, u∉endpointSlopes limit source k) ∧
      ∀ i, EscapesWithReflectingTips (configs i) ⟨sources i,(h,h*u)⟩ ∧
        Escapes (configs i) ⟨sources i,(h,h*u)⟩ := by
  let combined (i k : ℕ) := exceptions i k ++ endpointSlopes (configs i) (sources i) k
  let lists (k : ℕ) := endpointSlopes limit source k ++
    (List.range (k+1)).flatMap (fun i => (List.range (k+1)).flatMap (combined i))
  obtain ⟨u,lower,upper,clear⟩ := avoid_finite_lists lists lo hi width
  have limitClear (k : ℕ) : u∉endpointSlopes limit source k :=
    fun member => clear k (List.mem_append_left _ member)
  have avoids (i k : ℕ) : u∉combined i k := by
    intro member
    let depth := max i k
    have index : i∈List.range (depth+1) := List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_max_left i k))
    have level : k∈List.range (depth+1) := List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_max_right i k))
    have listed : u∈(List.range (depth+1)).flatMap (fun j => (List.range (depth+1)).flatMap (combined j)) :=
      List.mem_flatMap.mpr ⟨i,index,List.mem_flatMap.mpr ⟨k,level,member⟩⟩
    exact clear depth (List.mem_append_right _ listed)
  refine ⟨u,lower,upper,limitClear,?_⟩
  intro i
  have regular (k : ℕ) : u∉endpointSlopes (configs i) (sources i) k :=
    fun member => avoids i k (List.mem_append_right _ member)
  have free := openEscape i u (fun k member => avoids i k (List.mem_append_left _ member))
  exact ⟨(escapes_agree axis regular).mpr free,free⟩

theorem closed_first_unique {n : ℕ} {ms : Fin n → Mirror} {r : Ray}
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    {i j : Fin n} {s t : ℝ} (a : ClosedFirst ms r i s) (b : ClosedFirst ms r j t) : i=j ∧ s=t := by
  have same : s=t := by
    rcases lt_trichotomy s t with earlier | equal | later
    · exact (b.2 i s earlier a.1).elim
    · exact equal
    · exact (a.2 j t later b.1).elim
  subst t
  constructor
  · by_contra distinct
    exact Set.disjoint_left.mp (disjoint i j distinct) a.1.2.1 b.1.2.1
  · rfl

/-- A legal prefix gives a lower bound on the length of any escaping word. -/
theorem prefix_length_le_escape_length {n : ℕ} {ms : Fin n → Mirror}
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    {p w : List (Fin n)} {r a z : Ray} (prefixPath : ClosedFollows ms p r a)
    (escapePath : ClosedFollows ms w r z) (clear : ∀ i t, ¬ClosedContact z (ms i) t) :
    p.length≤w.length := by
  induction prefixPath generalizing w z with
  | nil => simp
  | @hit i s p r a first tail ih =>
    cases escapePath with
    | nil => exact (clear i s first.1).elim
    | @hit j t w _ _ second path =>
      obtain ⟨rfl,rfl⟩ := closed_first_unique disjoint first second
      exact Nat.succ_le_succ (ih path clear)

/-- A first hit in a disjoint scene cannot be skipped by an escape
certificate under the reflecting-tip rules. -/
theorem escape_tail_of_first {n : ℕ} {ms : Fin n → Mirror} {r : Ray} {i : Fin n} {t : ℝ}
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (first : ClosedFirst ms r i t) (escape : EscapesWithReflectingTips ms r) :
    EscapesWithReflectingTips ms (afterHit r (ms i) t) := by
  obtain ⟨word,z,walk,moving,clear⟩ := escape
  cases walk with
  | nil => exact (clear i t first.1).elim
  | hit atOther rest =>
    obtain ⟨rfl,rfl⟩ := closed_first_unique apart first atOther
    exact ⟨_,z,rest,moving,clear⟩

#print axioms common_escape_of_exception_lists
#print axioms prefix_length_le_escape_length
#print axioms escape_tail_of_first

end OMA.S_mo_286155.MirrorCommonEscape
