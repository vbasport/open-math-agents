import ObtuseMirrorPriority
import ObtuseLeftNearLeftEscape

namespace OMA.S_mo_286155.ObtuseEscapeBands

open MirrorTipConventions MirrorEndpointEvents MirrorWordUnfold
open MirrorSlopeSigns MirrorSlopePaths ObtusePrefixSlopeCells ObtuseEndpointOnlyCells
open ObtuseReflectingEndpointNeighborhood ObtuseMirrorPriority

/-- A bounded closed slope interval. Reversed bounds represent the empty set. -/
abbrev Band := ℝ × ℝ

def Band.contains (band : Band) (u : ℝ) : Prop := band.1≤u ∧ u≤band.2

noncomputable def Band.width (band : Band) : ℝ := max 0 (band.2-band.1)

private noncomputable def intersect (a b : Band) : Band :=
  (max a.1 b.1,min a.2 b.2)

private theorem in_intersect {a b : Band} {u : ℝ} :
    (intersect a b).contains u ↔ a.contains u ∧ b.contains u := by
  simp only [intersect,Band.contains,max_le_iff,le_min_iff]
  tauto

private noncomputable def restrict (offset rate : ℝ) (chart : Band) : Band :=
  if 0<rate then (max chart.1 (-offset/rate),chart.2)
  else if rate<0 then (chart.1,min chart.2 (-offset/rate))
  else if 0≤offset then chart else (1,0)

private theorem in_restrict {chart : Band} {offset rate u : ℝ} :
    (restrict offset rate chart).contains u ↔ chart.contains u ∧ 0≤offset+rate*u := by
  rcases lt_trichotomy rate 0 with neg | rfl | pos
  · have test : u≤ -offset/rate ↔ 0≤offset+rate*u := by
      rw [le_div_iff_of_neg neg]
      constructor <;> intro h <;> linarith only [h,show u*rate=rate*u by ring]
    simp only [restrict,neg.not_gt,neg,if_false,if_true,Band.contains,le_min_iff,test]
    tauto
  · by_cases nonnegative : 0≤offset
    · simp [restrict,nonnegative]
    · simp only [restrict,lt_irrefl,if_false,nonnegative,Band.contains,zero_mul,add_zero,and_false]
      exact ⟨fun h => (not_le_of_gt zero_lt_one) (h.1.trans h.2),False.elim⟩
  · have test : -offset/rate≤u ↔ 0≤offset+rate*u := by
      rw [div_le_iff₀ pos]
      constructor <;> intro h <;> linarith only [h,show u*rate=rate*u by ring]
    simp only [restrict,pos,if_true,Band.contains,max_le_iff,test]
    tauto

/-- Two weak affine inequalities cut out a closed interval
inside any bounded interval, including when the result is empty. -/
noncomputable def affineBand (chart : Band) (firstOffset firstRate secondOffset secondRate : ℝ) : Band :=
  intersect (restrict firstOffset firstRate chart) (restrict secondOffset secondRate chart)

theorem in_affineBand {chart : Band} {firstOffset firstRate secondOffset secondRate u : ℝ} :
    (affineBand chart firstOffset firstRate secondOffset secondRate).contains u ↔
      chart.contains u ∧ 0≤firstOffset+firstRate*u ∧ 0≤secondOffset+secondRate*u := by
  rw [affineBand,in_intersect,in_restrict,in_restrict]
  tauto

#print axioms in_affineBand

private noncomputable def endpointConstraint (o e : Point) (sign : ℝ) (chart : Band) : Band :=
  restrict (sign*(e.2-o.2)) (sign*(o.1-e.1)) chart

private theorem in_endpointConstraint {o e : Point} {sign : ℝ} {chart : Band} {u : ℝ} :
    (endpointConstraint o e sign chart).contains u ↔
      chart.contains u ∧ 0≤sign*(e.2-o.2-u*(e.1-o.1)) := by
  rw [endpointConstraint,in_restrict]
  rw [show sign*(e.2-o.2)+sign*(o.1-e.1)*u=sign*(e.2-o.2-u*(e.1-o.1)) by ring]

/-- Slopes in the bounded chart reaching the mirror. Each end of the
band comes from the chart boundary or a line through a mirror endpoint. -/
noncomputable def contactBand (o : Point) (m : Mirror) (chart : Band) : Band :=
  if 0<numerator o m then
    intersect (endpointConstraint o m.startPoint (-1) chart) (endpointConstraint o m.endPoint 1 chart)
  else if numerator o m<0 then
    intersect (endpointConstraint o m.startPoint 1 chart) (endpointConstraint o m.endPoint (-1) chart)
  else (1,0)

theorem in_contactBand {o : Point} {m : Mirror} {chart : Band} {u : ℝ} :
    (contactBand o m chart).contains u ↔
      chart.contains u ∧ ClosedContact ⟨o,(1,u)⟩ m (time o m u) := by
  rw [closed_contact_iff_oriented_tip_signs]
  rcases lt_trichotomy (numerator o m) 0 with neg | zero | pos
  · simp only [contactBand,neg,neg.not_gt,if_false,if_true,in_intersect,in_endpointConstraint,
      one_mul,neg_one_mul,neg_nonneg,left,right,false_and,true_and,false_or]
    tauto
  · simp only [contactBand,zero,lt_irrefl,if_false,Band.contains,false_and,or_self,and_false]
    exact ⟨fun h => (not_le_of_gt zero_lt_one) (h.1.trans h.2),False.elim⟩
  · simp only [contactBand,pos,pos.not_gt,if_true,in_intersect,in_endpointConstraint,
      one_mul,neg_one_mul,neg_nonneg,left,right,true_and,false_and,or_false]
    tauto

private theorem misses_near_left (bands : List Band) (lo : ℝ)
    (missing : ∀ band∈bands, ¬band.contains lo) :
    ∃ hi, lo<hi ∧ ∀ u, lo≤u → u≤hi → ∀ band∈bands, ¬band.contains u := by
  induction bands with
  | nil => exact ⟨lo+1,by linarith,by simp⟩
  | cons head tail ih =>
    obtain ⟨hi,wide,missTail⟩ := ih (fun band mem => missing band (List.mem_cons_of_mem _ mem))
    have missHead := missing head (by simp)
    by_cases after : head.2<lo
    · refine ⟨hi,wide,fun u lower upper band mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | later
      · exact fun inside => (after.trans_le lower).not_ge inside.2
      · exact missTail u lower upper band later
    · have before : lo<head.1 := by
        by_contra! reached
        exact missHead ⟨reached,le_of_not_gt after⟩
      let near := min hi ((lo+head.1)/2)
      have midpoint : lo<(lo+head.1)/2 := by linarith only [before]
      refine ⟨near,lt_min wide midpoint,fun u lower upper band mem => ?_⟩
      have endBefore : near<head.1 :=
        (min_le_right _ _).trans_lt (by linarith only [before])
      rcases List.mem_cons.mp mem with rfl | later
      · exact fun inside => (upper.trans_lt endBefore).not_ge inside.1
      · exact missTail u lower (upper.trans (min_le_left _ _)) band later

private theorem member_covering_left {bands : List Band} {lo hi : ℝ} (wide : lo<hi)
    (covers : ∀ u, lo<u → u<hi → ∃ band∈bands, band.contains u) :
    ∃ band∈bands, band.contains lo := by
  by_contra! missing
  obtain ⟨r,room,miss⟩ := misses_near_left bands lo missing
  let limit := min hi r
  have larger : lo<limit := lt_min wide room
  let u := (lo+limit)/2
  have left : lo<u := by dsimp [u]; linarith only [larger]
  have right : u<limit := by dsimp [u]; linarith only [larger]
  obtain ⟨band,mem,inside⟩ := covers u left (right.trans_le (min_le_left _ _))
  exact miss u left.le (right.le.trans (min_le_right _ _)) band mem inside

private theorem width_nonnegative (bands : List Band) :
    0≤(bands.map Band.width).sum := by
  induction bands with
  | nil => simp
  | cons head tail ih =>
    exact add_nonneg (le_max_left _ _) ih

/-- Covering an open interval with finitely many closed bands requires
at least its width, even if some bands are empty or overlap. -/
theorem width_le_of_covered (bands : List Band) {lo hi : ℝ} (wide : lo<hi)
    (covers : ∀ u, lo<u → u<hi → ∃ band∈bands, band.contains u) :
    hi-lo≤(bands.map Band.width).sum := by
  classical
  have prove (n : ℕ) :
      ∀ (bands : List Band) (lo hi : ℝ), bands.length=n → lo<hi →
        (∀ u, lo<u → u<hi → ∃ band∈bands, band.contains u) →
        hi-lo≤(bands.map Band.width).sum := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro bands lo hi length wide covers
      obtain ⟨band,mem,inside⟩ := member_covering_left wide covers
      let rest := bands.erase band
      have perm : bands.Perm (band::rest) := List.perm_cons_erase mem
      have smaller : rest.length<n := by
        have size := perm.length_eq
        simp only [List.length_cons,length] at size
        omega
      have sumEq := (perm.map Band.width).sum_eq
      simp only [List.map_cons,List.sum_cons] at sumEq
      rw [sumEq]
      have width : band.2-lo≤band.width :=
        (sub_le_sub_left inside.1 _).trans (le_max_right 0 _)
      by_cases long : hi≤band.2
      · exact ((sub_le_sub_right long _).trans width).trans
          (le_add_of_nonneg_right (width_nonnegative rest))
      · have tailCover (u : ℝ) (loU : band.2<u) (uHi : u<hi) :
            ∃ other∈rest, other.contains u := by
          obtain ⟨other,found,hit⟩ := covers u (inside.2.trans_lt loU) uHi
          rcases List.mem_cons.mp (perm.mem_iff.mp found) with same | remainder
          · exact (loU.not_ge (same ▸ hit.2)).elim
          · exact ⟨other,remainder,hit⟩
        have tail := ih rest.length smaller rest band.2 hi rfl (lt_of_not_ge long) tailCover
        linarith only [tail,width]
  exact prove bands.length bands lo hi rfl wide covers

theorem gap_of_width_lt (bands : List Band) {lo hi : ℝ} (wide : lo<hi)
    (short : (bands.map Band.width).sum<hi-lo) :
    ∃ u, lo<u ∧ u<hi ∧ ∀ band∈bands, ¬band.contains u := by
  by_contra! noGap
  exact short.not_ge (width_le_of_covered bands wide noGap)

private theorem enclosing_edges (edges : List ℝ) {lo hi u : ℝ} (lower : lo≤u) (upper : u<hi) :
    ∃ a b, a∈lo::hi::edges ∧ b∈lo::hi::edges ∧
      lo≤a ∧ a≤u ∧ u<b ∧ b≤hi ∧ ∀ x∈edges, x≤a ∨ b≤x := by
  induction edges with
  | nil => exact ⟨lo,hi,by simp,by simp,le_rfl,lower,upper,le_rfl,by simp⟩
  | cons x rest ih =>
    obtain ⟨a,b,aMem,bMem,aLow,aHigh,bLow,bHigh,noInterior⟩ := ih
    have keep (y : ℝ) (mem : y∈lo::hi::rest) : y∈lo::hi::x::rest := by
      simp only [List.mem_cons] at mem ⊢
      tauto
    by_cases left : x≤u
    · let a' := max a x
      have member : a'∈lo::hi::x::rest := by
        rcases le_total a x with order | order
        · simp [a',max_eq_right order]
        · rw [show a'=max a x from rfl,max_eq_left order]
          exact keep a aMem
      refine ⟨a',b,member,keep b bMem,aLow.trans (le_max_left _ _),max_le aHigh left,
        bLow,bHigh,fun y mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | old
      · exact .inl (le_max_right _ _)
      · exact (noInterior y old).imp (·.trans (le_max_left _ _)) id
    · let b' := min b x
      have member : b'∈lo::hi::x::rest := by
        rcases le_total b x with order | order
        · rw [show b'=min b x from rfl,min_eq_left order]
          exact keep b bMem
        · simp [b',min_eq_right order]
      refine ⟨a,b',keep a aMem,member,aLow,aHigh,lt_min bLow (lt_of_not_ge left),
        (min_le_left _ _).trans bHigh,fun y mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | old
      · exact .inr (min_le_right _ _)
      · exact (noInterior y old).imp id ((min_le_left _ _).trans ·)

/-- The endpoints of the chart and the candidate mirror bands.
A midpoint between consecutive distinct edges represents their
open cell, even if a mirror can be hit exactly at an edge. -/
noncomputable def bandEdges (lo hi : ℝ) (bands : List Band) : List ℝ :=
  lo::hi::bands.flatMap fun band => [band.1,band.2]

/-- A finite list of closed blocked intervals leaves an open gap
exactly when a midpoint of a pair of its edges is uncovered.
Pairs may include either endpoint of the original interval. -/
theorem gap_iff_edge_midpoint (bands : List Band) {lo hi : ℝ} :
    (∃ u, lo<u ∧ u<hi ∧ ∀ band∈bands, ¬band.contains u) ↔
      ∃ a∈bandEdges lo hi bands, ∃ b∈bandEdges lo hi bands,
        lo≤a ∧ a<b ∧ b≤hi ∧ ∀ band∈bands, ¬band.contains ((a+b)/2) := by
  constructor
  · rintro ⟨u,lower,upper,missing⟩
    obtain ⟨a,b,aMem,bMem,aLow,aHigh,bLow,bHigh,noInterior⟩ :=
      enclosing_edges (bands.flatMap fun band => [band.1,band.2]) lower.le upper
    have ordered := aHigh.trans_lt bLow
    refine ⟨a,aMem,b,bMem,aLow,ordered,bHigh,fun band member hit => ?_⟩
    have leftMem : band.1∈bands.flatMap (fun interval => [interval.1,interval.2]) :=
      List.mem_flatMap.mpr ⟨band,member,by simp⟩
    have rightMem : band.2∈bands.flatMap (fun interval => [interval.1,interval.2]) :=
      List.mem_flatMap.mpr ⟨band,member,by simp⟩
    have midLeft : a<(a+b)/2 := by linarith only [ordered]
    have midRight : (a+b)/2<b := by linarith only [ordered]
    have bandLo : band.1≤a := (noInterior _ leftMem).resolve_right (hit.1.trans_lt midRight).not_ge
    have bandHi : b≤band.2 := (noInterior _ rightMem).resolve_left (midLeft.trans_le hit.2).not_ge
    exact missing band member ⟨bandLo.trans aHigh,bLow.le.trans bandHi⟩
  · rintro ⟨a,_,b,_,aLow,ordered,bHigh,missing⟩
    exact ⟨(a+b)/2,by linarith only [aLow,ordered],by linarith only [bHigh,ordered],missing⟩

#print axioms gap_iff_edge_midpoint

/-- At a reachable prefix, the possible next contacts are the
unfolded mirror bands after the previous hit in the priority order. -/
theorem physical_contact_iff_after {n : ℕ} {ms : Fin n → Mirror}
    {word before after : List (Fin n)} {o : Point} {chart : Band} {u : ℝ}
    {a : Ray} {j i : Fin n} (path : ClosedFollows ms word ⟨o,(1,u)⟩ a)
    (last : some j=word.getLast?) (inside : chart.contains u)
    (disjoint : ∀ p q, p≠q → Disjoint (ms p).closedSegment (ms q).closedSegment)
    (covers : (before++j::after).Perm (List.finRange n))
    (sorted : (before++j::after).Pairwise (fun p q => Present o (copy ms word) u p →
      Present o (copy ms word) u q → time o (copy ms word p) u≤time o (copy ms word q) u)) :
    (∃ t, ClosedContact a (ms i) t) ↔ i∈after ∧ (contactBand o (copy ms word i) chart).contains u := by
  obtain ⟨T,state⟩ := exists_closed_checkpoint path
  have previous := state.previous_hit j last
  have pastTime := (closed_chart_test.mp previous).2.1
  have prevPresent : Present o (copy ms word) u j := by
    unfold Present
    rwa [←pastTime]
  constructor
  · rintro ⟨t,hit⟩
    have unfolded := (closed_chart_contact state hit.1 i).mp hit
    have atTime := (closed_chart_test.mp unfolded).2.1
    have active : Present o (copy ms word) u i := by
      unfold Present
      rwa [←atTime]
    refine ⟨?_,in_contactBand.mpr ⟨inside,active⟩⟩
    have mem := covers.mem_iff.mpr (List.mem_finRange i)
    rcases List.mem_append.mp mem with earlier | tail
    · have ordered := (List.pairwise_append.mp sorted).2.2 i earlier
        j (List.mem_cons_self ..) active prevPresent
      linarith only [atTime,pastTime,ordered,hit.1]
    · rcases List.mem_cons.mp tail with rfl | later
      · linarith only [atTime,pastTime,hit.1]
      · exact later
  · rintro ⟨later,band⟩
    have active : Present o (copy ms word) u i := (in_contactBand.mp band).2
    have afterOrder := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1
      i later prevPresent active
    have distinct : j≠i := by
      have unique := covers.nodup_iff.mpr (List.nodup_finRange n)
      have tail := (List.nodup_append.mp unique).2.1
      exact fun same => (List.nodup_cons.mp tail).1 (same.symm ▸ later)
    have copiesDisjoint : Disjoint (copy ms word j).closedSegment (copy ms word i).closedSegment :=
      (MirrorFrame.map_disjoint (frame (word.map ms)) (ms j) (ms i)).mpr (disjoint j i distinct)
    have nonTie : time o (copy ms word j) u≠time o (copy ms word i) u := by
      intro equal
      have landing := active.2.1
      rw [←equal] at landing
      exact Set.disjoint_left.mp copiesDisjoint prevPresent.2.1 landing
    have strictlyLater : T<time o (copy ms word i) u :=
      pastTime.symm ▸ lt_of_le_of_ne afterOrder nonTie
    let t := time o (copy ms word i) u-T
    refine ⟨t,(closed_chart_contact state (sub_pos.mpr strictlyLater) i).mpr ?_⟩
    rw [show T+t=time o (copy ms word i) u by dsimp [t]; ring]
    exact active

/-- Any uncovered slope in a chart from which a prefix is reachable
escapes directly after that prefix. Every uncovered slope can be
checked by the same list of projected endpoint intervals. -/
theorem escape_after_prefix_of_band_gap {n : ℕ} {ms : Fin n → Mirror}
    {word before after : List (Fin n)} {o : Point} {chart : Band} {u : ℝ} {a : Ray} {j : Fin n}
    (path : ClosedFollows ms word ⟨o,(1,u)⟩ a)
    (last : some j=word.getLast?) (inside : chart.contains u)
    (disjoint : ∀ p q, p≠q → Disjoint (ms p).closedSegment (ms q).closedSegment)
    (covers : (before++j::after).Perm (List.finRange n))
    (sorted : (before++j::after).Pairwise (fun p q => Present o (copy ms word) u p →
      Present o (copy ms word) u q → time o (copy ms word p) u≤time o (copy ms word q) u))
    (missing : ∀ i∈after, ¬(contactBand o (copy ms word i) chart).contains u) :
    EscapesWithReflectingTips ms ⟨o,(1,u)⟩ := by
  refine ⟨word,a,path,?_,fun i t hit => ?_⟩
  · intro zero
    have direction := (closed_unfolded path).1
    rw [zero] at direction
    have first := congrArg Prod.fst direction
    simp [Orthogonal.apply] at first
  · obtain ⟨member,contact⟩ :=
      (physical_contact_iff_after path last inside disjoint covers sorted).mp ⟨t,hit⟩
    exact missing i member contact

/-- On a launch interval reaching a fixed prefix, the sum of the
widths of the remaining mirror bands bounds the range they can
block. A strict width deficit guarantees an escaping direction. -/
theorem escape_after_prefix_of_width_lt {n : ℕ} {ms : Fin n → Mirror}
    {word before after : List (Fin n)} {o : Point} {lo hi : ℝ} {j : Fin n}
    (wide : lo<hi) (last : some j=word.getLast?)
    (disjoint : ∀ p q, p≠q → Disjoint (ms p).closedSegment (ms q).closedSegment)
    (covers : (before++j::after).Perm (List.finRange n))
    (sorted : (before++j::after).Pairwise (fun p q => ∀ u∈Set.Icc lo hi,
      Present o (copy ms word) u p → Present o (copy ms word) u q →
        time o (copy ms word p) u≤time o (copy ms word q) u))
    (reached : ∀ u, lo<u → u<hi → ∃ a, ClosedFollows ms word ⟨o,(1,u)⟩ a)
    (short : (after.map fun i => (contactBand o (copy ms word i) (lo,hi)).width).sum<hi-lo) :
    ∃ u, lo<u ∧ u<hi ∧ EscapesWithReflectingTips ms ⟨o,(1,u)⟩ := by
  let bands := after.map fun i => contactBand o (copy ms word i) (lo,hi)
  have widthSum : (bands.map Band.width).sum<hi-lo := by
    simpa only [bands,List.map_map,Function.comp_def] using short
  obtain ⟨u,lower,upper,missing⟩ := gap_of_width_lt bands wide widthSum
  obtain ⟨a,path⟩ := reached u lower upper
  have inside : Band.contains (lo,hi) u := ⟨lower.le,upper.le⟩
  have order := sorted.imp (fun ordered => ordered u ⟨lower.le,upper.le⟩)
  exact ⟨u,lower,upper,escape_after_prefix_of_band_gap path last inside disjoint covers order
    (fun i member => missing _ (List.mem_map_of_mem member))⟩

/-- For a chart reaching a common prefix, this is an exact finite
test for escape with no further reflections. Its tests include the
actual finite mirrors in the unfolded scene. -/
theorem clear_after_prefix_iff_edge_midpoint {n : ℕ} {ms : Fin n → Mirror}
    {word before after : List (Fin n)} {o : Point} {lo hi : ℝ} {j : Fin n}
    (last : some j=word.getLast?)
    (disjoint : ∀ p q, p≠q → Disjoint (ms p).closedSegment (ms q).closedSegment)
    (covers : (before++j::after).Perm (List.finRange n))
    (sorted : (before++j::after).Pairwise (fun p q => ∀ u∈Set.Icc lo hi,
      Present o (copy ms word) u p → Present o (copy ms word) u q →
        time o (copy ms word p) u≤time o (copy ms word q) u))
    (reached : ∀ u, lo<u → u<hi → ∃ a, ClosedFollows ms word ⟨o,(1,u)⟩ a) :
    let bands := after.map fun i => contactBand o (copy ms word i) (lo,hi)
    (∃ u, lo<u ∧ u<hi ∧ ∃ a, ClosedFollows ms word ⟨o,(1,u)⟩ a ∧
      ∀ i t, ¬ClosedContact a (ms i) t) ↔
    ∃ l∈bandEdges lo hi bands, ∃ r∈bandEdges lo hi bands,
      lo≤l ∧ l<r ∧ r≤hi ∧ ∀ band∈bands, ¬band.contains ((l+r)/2) := by
  dsimp only
  rw [←gap_iff_edge_midpoint]
  constructor
  · rintro ⟨u,lower,upper,a,path,clear⟩
    have inside : Band.contains (lo,hi) u := ⟨lower.le,upper.le⟩
    have order := sorted.imp (fun ordered => ordered u ⟨lower.le,upper.le⟩)
    refine ⟨u,lower,upper,fun band member blocked => ?_⟩
    obtain ⟨i,inTail,rfl⟩ := List.mem_map.mp member
    obtain ⟨t,hit⟩ := (physical_contact_iff_after path last inside disjoint covers order).mpr
      ⟨inTail,blocked⟩
    exact clear i t hit
  · rintro ⟨u,lower,upper,missing⟩
    obtain ⟨a,path⟩ := reached u lower upper
    have inside : Band.contains (lo,hi) u := ⟨lower.le,upper.le⟩
    have order := sorted.imp (fun ordered => ordered u ⟨lower.le,upper.le⟩)
    refine ⟨u,lower,upper,a,path,fun i t hit => ?_⟩
    obtain ⟨inTail,blocked⟩ := (physical_contact_iff_after path last inside disjoint covers order).mp ⟨t,hit⟩
    exact missing _ (List.mem_map_of_mem inTail) blocked

/-- A chart restricted to the chosen next mirror's band and outside
the intervening priority bands can continue that reflection word. -/
theorem follow_next_of_priority_bands {n : ℕ} {ms : Fin n → Mirror}
    {word before intervening after : List (Fin n)} {o : Point} {chart : Band} {u : ℝ}
    {a : Ray} {j i : Fin n} (path : ClosedFollows ms word ⟨o,(1,u)⟩ a)
    (last : some j=word.getLast?) (different : j≠i) (inside : chart.contains u)
    (disjoint : ∀ p q, p≠q → Disjoint (ms p).closedSegment (ms q).closedSegment)
    (covers : (before++j::(intervening++i::after)).Perm (List.finRange n))
    (sorted : (before++j::(intervening++i::after)).Pairwise (fun p q => Present o (copy ms word) u p →
      Present o (copy ms word) u q → time o (copy ms word p) u≤time o (copy ms word q) u))
    (reaches : (contactBand o (copy ms word i) chart).contains u)
    (missing : ∀ k∈intervening, ¬(contactBand o (copy ms word k) chart).contains u) :
    ∃ b, ClosedFollows ms (word++[i]) ⟨o,(1,u)⟩ b := by
  obtain ⟨T,state⟩ := exists_closed_checkpoint path
  have hit := first_after_previous_in_priority state last different disjoint covers sorted
    (fun k member active => missing k member (in_contactBand.mpr ⟨inside,active⟩))
    (in_contactBand.mp reaches).2
  exact ⟨_,append_first path hit⟩

#print axioms clear_after_prefix_iff_edge_midpoint
#print axioms follow_next_of_priority_bands

/-- The empty prefix is handled by the same priority order, with
every present mirror before the target required to miss. -/
theorem follow_first_of_priority_bands {n : ℕ} {ms : Fin n → Mirror}
    {before after : List (Fin n)} {o : Point} {chart : Band} {u : ℝ}
    (i : Fin n) (inside : chart.contains u)
    (covers : (before++i::after).Perm (List.finRange n))
    (sorted : (before++i::after).Pairwise (fun p q => Present o (copy ms []) u p →
      Present o (copy ms []) u q → time o (copy ms [] p) u≤time o (copy ms [] q) u))
    (reaches : (contactBand o (copy ms [] i) chart).contains u)
    (missing : ∀ k∈before, ¬(contactBand o (copy ms [] k) chart).contains u) :
    ∃ a, ClosedFollows ms [i] ⟨o,(1,u)⟩ a := by
  have path : ClosedFollows ms [] ⟨o,(1,u)⟩ ⟨o,(1,u)⟩ := .nil _
  obtain ⟨T,state⟩ := exists_closed_checkpoint path
  have zero := state.empty_time rfl
  have active : Present o (copy ms []) u i := (in_contactBand.mp reaches).2
  have later : T<time o (copy ms [] i) u := zero.symm ▸ active.1
  have hit := first_of_priority_scan state covers sorted
    (fun k member candidate => (missing k member (in_contactBand.mpr ⟨inside,candidate⟩)).elim)
    active later
  exact ⟨_,append_first path hit⟩

theorem band_edge_count (lo hi : ℝ) (bands : List Band) :
    (bandEdges lo hi bands).length=2*bands.length+2 := by
  have endpoints (xs : List Band) :
      (xs.flatMap fun band => [band.1,band.2]).length=2*xs.length := by
    induction xs with
    | nil => simp
    | cons head tail ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  simp only [bandEdges,List.length_cons,endpoints]

/-- After a reflection in a four-mirror scene there are at most
eight edge entries in the exact midpoint search. -/
theorem band_edge_count_four {o : Point} {ms : Fin 4 → Mirror}
    {word before after : List (Fin 4)} {lo hi : ℝ} {j : Fin 4}
    (covers : (before++j::after).Perm (List.finRange 4)) :
    (bandEdges lo hi (after.map fun i => contactBand o (copy ms word i) (lo,hi))).length≤8 := by
  have count := covers.length_eq
  simp only [List.length_append,List.length_cons,List.length_finRange] at count
  rw [band_edge_count,List.length_map]
  omega

#print axioms follow_first_of_priority_bands
#print axioms band_edge_count_four

/-- A list of unfolded terminal copies can cover surviving directions
from many different reflection words. If their combined angular widths
are too small, some launch in the chart must escape. -/
theorem escape_of_small_terminal_band_cover {n : ℕ} {ms : Fin n → Mirror}
    {o : Point} {lo hi : ℝ} (wide : lo<hi) (copies : List Mirror)
    (short : (copies.map fun m => (contactBand o m (lo,hi)).width).sum<hi-lo)
    (cover : ∀ u, lo<u → u<hi → ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩ →
      ∃ (word : List (Fin n)) (a : Ray) (i : Fin n),
        ClosedFollows ms word ⟨o,(1,u)⟩ a ∧ some i=word.getLast? ∧ copy ms word i∈copies) :
    ∃ u, lo<u ∧ u<hi ∧ EscapesWithReflectingTips ms ⟨o,(1,u)⟩ := by
  let bands := copies.map fun m => contactBand o m (lo,hi)
  have widthSum : (bands.map Band.width).sum<hi-lo := by
    simpa only [bands,List.map_map,Function.comp_def] using short
  obtain ⟨u,lower,upper,missing⟩ := gap_of_width_lt bands wide widthSum
  refine ⟨u,lower,upper,?_⟩
  by_contra trapped
  obtain ⟨word,a,i,path,last,member⟩ := cover u lower upper trapped
  obtain ⟨T,state⟩ := exists_closed_checkpoint path
  have hit := state.previous_hit i last
  have atTime := (closed_chart_test.mp hit).2.1
  have band : (contactBand o (copy ms word i) (lo,hi)).contains u :=
    in_contactBand.mpr ⟨⟨lower.le,upper.le⟩,atTime ▸ hit⟩
  exact missing _ (List.mem_map_of_mem member) band

#print axioms escape_of_small_terminal_band_cover

/-- A sequence of intervals that extends its coverage strictly to
the right at every step. Consecutive intervals share the preceding
right endpoint, so a chain covers its full range. -/
inductive BandChain {α : Type*} (band : α → Band) : ℝ → ℝ → List α → Prop
  | finish {lo hi : ℝ} {i : α}
      (starts : (band i).contains lo) (advances : lo<(band i).2) (ends : hi≤(band i).2) :
      BandChain band lo hi [i]
  | extend {lo hi : ℝ} {i : α} {rest : List α}
      (starts : (band i).contains lo) (advances : lo<(band i).2)
      (tail : BandChain band (band i).2 hi rest) : BandChain band lo hi (i::rest)

theorem BandChain.covers {α : Type*} {band : α → Band} {lo hi : ℝ} {indices : List α}
    (chain : BandChain band lo hi indices) {u : ℝ} (lower : lo≤u) (upper : u≤hi) :
    ∃ i∈indices, (band i).contains u := by
  induction chain with
  | finish starts _ ends => exact ⟨_,by simp,starts.1.trans lower,upper.trans ends⟩
  | @extend _ _ current _ starts _ _ ih =>
    by_cases before : u≤(band current).2
    · exact ⟨_,by simp,starts.1.trans lower,before⟩
    · obtain ⟨i,mem,covers⟩ := ih (le_of_not_ge before) upper
      exact ⟨i,List.mem_cons_of_mem _ mem,covers⟩

theorem BandChain.right_above {α : Type*} {band : α → Band} {lo hi : ℝ} {indices : List α}
    (chain : BandChain band lo hi indices) : ∀ i∈indices, lo<(band i).2 := by
  induction chain with
  | finish _ advances _ =>
    intro i mem
    rcases List.mem_singleton.mp mem with rfl
    exact advances
  | extend _ advances _ rest =>
    intro i mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact advances
    · exact advances.trans (rest i later)

theorem BandChain.nodup {α : Type*} {band : α → Band} {lo hi : ℝ} {indices : List α}
    (chain : BandChain band lo hi indices) : indices.Nodup := by
  induction chain with
  | finish => simp
  | extend _ _ tail unique =>
    refine List.nodup_cons.mpr ⟨fun member => (lt_irrefl _) (tail.right_above _ member),unique⟩

private theorem advancing_band {α : Type*} (band : α → Band) {indices : List α}
    {lo hi : ℝ} (wide : lo<hi)
    (covers : ∀ u, lo<u → u<hi → ∃ i∈indices, (band i).contains u) :
    ∃ i∈indices, (band i).contains lo ∧ lo<(band i).2 := by
  classical
  let active := indices.filter fun i => decide (lo<(band i).2)
  have activeCovers (u : ℝ) (lower : lo<u) (upper : u<hi) :
      ∃ b ∈ active.map band, b.contains u := by
    obtain ⟨i,mem,hit⟩ := covers u lower upper
    have still : i∈active := List.mem_filter.mpr ⟨mem,decide_eq_true (lower.trans_le hit.2)⟩
    exact ⟨band i,List.mem_map_of_mem still,hit⟩
  obtain ⟨b,mem,atLeft⟩ := member_covering_left wide activeCovers
  obtain ⟨i,activeMember,rfl⟩ := List.mem_map.mp mem
  obtain ⟨member,beyond⟩ := List.mem_filter.mp activeMember
  exact ⟨i,member,atLeft,of_decide_eq_true beyond⟩

/-- An open interval is fully covered by a finite family of closed
bands exactly when a strictly advancing chain bridges its ends. A
band cannot occur twice in the chain. -/
theorem covering_chain_iff {α : Type*} (band : α → Band) (indices : List α)
    {lo hi : ℝ} (wide : lo<hi) :
    (∀ u, lo<u → u<hi → ∃ i∈indices, (band i).contains u) ↔
      ∃ chain : List α, (∀ i∈chain, i∈indices) ∧ BandChain band lo hi chain := by
  constructor
  · classical
    have find (n : ℕ) : ∀ (items : List α) (lo hi : ℝ), items.length=n → lo<hi →
        (∀ u, lo<u → u<hi → ∃ i∈items, (band i).contains u) →
        ∃ chain : List α, (∀ i∈chain, i∈items) ∧ BandChain band lo hi chain := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro items lo hi length wide covered
        obtain ⟨i,member,starts,advances⟩ := advancing_band band wide covered
        by_cases done : hi≤(band i).2
        · refine ⟨[i],?_,.finish starts advances done⟩
          intro other inChain
          rcases List.mem_singleton.mp inChain with rfl
          exact member
        · let rest := items.erase i
          have perm : items.Perm (i::rest) := List.perm_cons_erase member
          have smaller : rest.length<n := by
            have size := perm.length_eq
            simp only [List.length_cons,length] at size
            omega
          have coveredRest (u : ℝ) (lower : (band i).2<u) (upper : u<hi) :
              ∃ j∈rest, (band j).contains u := by
            obtain ⟨j,found,hit⟩ := covered u (advances.trans lower) upper
            rcases List.mem_cons.mp (perm.mem_iff.mp found) with rfl | remainder
            · exact (lower.not_ge hit.2).elim
            · exact ⟨j,remainder,hit⟩
          obtain ⟨chain,subset,witness⟩ := ih rest.length smaller rest (band i).2 hi rfl
            (lt_of_not_ge done) coveredRest
          refine ⟨i::chain,?_,.extend starts advances witness⟩
          intro j inChain
          rcases List.mem_cons.mp inChain with rfl | later
          · exact member
          · exact perm.mem_iff.mpr (List.mem_cons_of_mem _ (subset j later))
    exact find indices.length indices lo hi rfl wide
  · rintro ⟨chain,subset,witness⟩ u lower upper
    obtain ⟨i,member,covered⟩ := witness.covers lower.le upper.le
    exact ⟨i,subset i member,covered⟩

/-- If every launch that reaches the prefix reflects at least once
more, the subsequent mirrors contain an overlapping chain of bands
from the left edge of the launch interval to the right edge. -/
theorem blocking_chain_after_prefix {n : ℕ} {ms : Fin n → Mirror}
    {word before after : List (Fin n)} {o : Point} {lo hi : ℝ} {j : Fin n}
    (wide : lo<hi) (last : some j=word.getLast?)
    (disjoint : ∀ p q, p≠q → Disjoint (ms p).closedSegment (ms q).closedSegment)
    (priority : (before++j::after).Perm (List.finRange n))
    (sorted : (before++j::after).Pairwise (fun p q => ∀ u∈Set.Icc lo hi,
      Present o (copy ms word) u p → Present o (copy ms word) u q →
        time o (copy ms word p) u≤time o (copy ms word q) u))
    (reached : ∀ u, lo<u → u<hi → ∃ a, ClosedFollows ms word ⟨o,(1,u)⟩ a)
    (trapped : ∀ u, lo<u → u<hi → ¬EscapesWithReflectingTips ms ⟨o,(1,u)⟩) :
    ∃ chain, chain.length<n ∧ (∀ i∈chain, i∈after) ∧
      BandChain (fun i => contactBand o (copy ms word i) (lo,hi)) lo hi chain := by
  classical
  let band := fun i => contactBand o (copy ms word i) (lo,hi)
  have covered (u : ℝ) (lower : lo<u) (upper : u<hi) : ∃ i∈after, (band i).contains u := by
    by_contra! missing
    obtain ⟨a,path⟩ := reached u lower upper
    have inside : Band.contains (lo,hi) u := ⟨lower.le,upper.le⟩
    have order := sorted.imp (fun ordered => ordered u ⟨lower.le,upper.le⟩)
    exact trapped u lower upper
      (escape_after_prefix_of_band_gap path last inside disjoint priority order missing)
  obtain ⟨chain,subset,witness⟩ := (covering_chain_iff band after wide).mp covered
  have bound := witness.nodup.length_le_of_subset subset
  have count := priority.length_eq
  simp only [List.length_append,List.length_cons,List.length_finRange] at count
  exact ⟨chain,by omega,subset,witness⟩

#print axioms BandChain.covers
#print axioms covering_chain_iff
#print axioms blocking_chain_after_prefix

private theorem zero_of_restriction_edge {chart : Band} {offset rate u : ℝ}
    (inside : chart.1<u ∧ u<chart.2)
    (member : (restrict offset rate chart).contains u)
    (edge : u=(restrict offset rate chart).1 ∨ u=(restrict offset rate chart).2) :
    offset+rate*u=0 := by
  have rootValue (nz : rate≠0) (same : u= -offset/rate) : offset+rate*u=0 := by
    rw [same,mul_comm,div_mul_cancel₀ _ nz,add_neg_cancel]
  rcases lt_trichotomy rate 0 with neg | rfl | pos
  · simp only [restrict,neg,neg.not_gt,if_false,if_true] at edge
    rcases edge with left | right
    · exact (inside.1.ne' left).elim
    · apply rootValue neg.ne
      rcases le_total chart.2 (-offset/rate) with order | order
      · rw [min_eq_left order] at right
        exact (inside.2.ne right).elim
      · rwa [min_eq_right order] at right
  · by_cases nonnegative : 0≤offset
    · simp only [restrict,lt_irrefl,if_false,nonnegative,if_true] at edge
      exact (edge.elim inside.1.ne' inside.2.ne).elim
    · simp only [restrict,lt_irrefl,if_false,nonnegative,Band.contains] at member
      exact ((not_le_of_gt zero_lt_one) (member.1.trans member.2)).elim
  · simp only [restrict,pos,if_true] at edge
    rcases edge with left | right
    · apply rootValue pos.ne'
      rcases le_total (-offset/rate) chart.1 with order | order
      · rw [max_eq_left order] at left
        exact (inside.1.ne' left).elim
      · rwa [max_eq_right order] at left
    · exact (inside.2.ne right).elim

private theorem edge_of_intersect {a b : Band} {u : ℝ}
    (edge : u=(intersect a b).1 ∨ u=(intersect a b).2) :
    (u=a.1 ∨ u=a.2) ∨ (u=b.1 ∨ u=b.2) := by
  rcases edge with lower | upper
  · change u=max a.1 b.1 at lower
    rcases le_total a.1 b.1 with order | order
    · exact .inr (.inl (lower.trans (max_eq_right order)))
    · exact .inl (.inl (lower.trans (max_eq_left order)))
  · change u=min a.2 b.2 at upper
    rcases le_total a.2 b.2 with order | order
    · exact .inl (.inr (upper.trans (min_eq_left order)))
    · exact .inr (.inr (upper.trans (min_eq_right order)))

private theorem aligned_at_constraint_edge {o e : Point} {sign u : ℝ} {chart : Band}
    (inside : chart.1<u ∧ u<chart.2) (nonzero : sign≠0)
    (member : (endpointConstraint o e sign chart).contains u)
    (edge : u=(endpointConstraint o e sign chart).1 ∨ u=(endpointConstraint o e sign chart).2) :
    e.2-o.2-u*(e.1-o.1)=0 := by
  have zero := zero_of_restriction_edge inside member edge
  apply (mul_eq_zero.mp _).resolve_left nonzero
  calc
    sign*(e.2-o.2-u*(e.1-o.1)) =
      sign*(e.2-o.2)+sign*(o.1-e.1)*u := by ring
    _ = 0 := zero

/-- A nonempty mirror band can end strictly inside the chart only
along a line through a physical endpoint of the mirror copy. -/
theorem contactBand_edge_aligned {o : Point} {m : Mirror} {chart : Band} {u : ℝ}
    (inside : chart.1<u ∧ u<chart.2)
    (member : (contactBand o m chart).contains u)
    (edge : u=(contactBand o m chart).1 ∨ u=(contactBand o m chart).2) :
    left o m u=0 ∨ right o m u=0 := by
  have atConstraint (p q : ℝ) (pn : p≠0) (qn : q≠0)
      (equal : contactBand o m chart=
        intersect (endpointConstraint o m.startPoint p chart) (endpointConstraint o m.endPoint q chart)) :
      left o m u=0 ∨ right o m u=0 := by
    rw [equal,in_intersect] at member
    rw [equal] at edge
    exact (edge_of_intersect edge).imp
      (aligned_at_constraint_edge inside pn member.1)
      (aligned_at_constraint_edge inside qn member.2)
  rcases lt_trichotomy (numerator o m) 0 with neg | zero | pos
  · exact atConstraint 1 (-1) one_ne_zero (by norm_num) (by simp [contactBand,neg,neg.not_gt])
  · simp only [contactBand,zero,lt_irrefl,if_false,Band.contains] at member
    exact ((not_le_of_gt zero_lt_one) (member.1.trans member.2)).elim
  · exact atConstraint (-1) 1 (by norm_num) one_ne_zero (by simp [contactBand,pos])

private theorem aligned_contact_at_endpoint {o : Point} {m : Mirror} {u t : ℝ}
    (hit : ClosedContact ⟨o,(1,u)⟩ m t) (aligned : left o m u=0 ∨ right o m u=0) :
    advance o (1,u) t=m.startPoint ∨ advance o (1,u) t=m.endPoint := by
  obtain ⟨parameter,_,_,position⟩ := hit.2.1
  change advance o (1,u) t=advance m.startPoint m.tangent parameter at position
  have value := congrArg (fun z : Point => z.2-o.2-u*(z.1-o.1)) position
  have transverse := (closed_chart_test.mp hit).1
  have coordinate : left o m u+parameter*denominator o m u=0 := by
    dsimp [advance,Mirror.tangent] at value
    dsimp [denominator,left,right]
    linarith only [show (o.2+t*u-o.2-u*(o.1+t*1-o.1))=0 by ring,value]
  rcases aligned with atStart | atEnd
  · left
    have zero : parameter=0 :=
      (mul_eq_zero.mp (by simpa only [atStart,zero_add] using coordinate)).resolve_right transverse
    rw [position,zero]
    simp [advance]
  · right
    have point : parameter=1 := by
      have zero : (parameter-1)*denominator o m u=0 := by
        change right o m u=0 at atEnd
        unfold denominator at coordinate ⊢
        rw [atEnd] at coordinate ⊢
        linarith only [coordinate]
      exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right transverse)
    rw [position,point]
    apply Prod.ext <;> dsimp [advance,Mirror.tangent] <;> ring

/-- If successive mirror bands merely touch at an interior slope,
the same unfolded ray passes through a tip of each mirror. -/
theorem touching_bands_align_two_tips {o : Point} {m l : Mirror} {chart : Band} {u : ℝ}
    (inside : chart.1<u ∧ u<chart.2)
    (first : (contactBand o m chart).contains u) (second : (contactBand o l chart).contains u)
    (firstEdge : u=(contactBand o m chart).2) (secondEdge : u=(contactBand o l chart).1) :
    (advance o (1,u) (time o m u)=m.startPoint ∨ advance o (1,u) (time o m u)=m.endPoint) ∧
    (advance o (1,u) (time o l u)=l.startPoint ∨ advance o (1,u) (time o l u)=l.endPoint) :=
  ⟨aligned_contact_at_endpoint (in_contactBand.mp first).2
      (contactBand_edge_aligned inside first (.inr firstEdge)),
    aligned_contact_at_endpoint (in_contactBand.mp second).2
      (contactBand_edge_aligned inside second (.inl secondEdge))⟩

#print axioms contactBand_edge_aligned
#print axioms touching_bands_align_two_tips

theorem BandChain.links {α : Type*} {band : α → Band} {lo hi : ℝ} {indices : List α}
    (chain : BandChain band lo hi indices) :
    indices.IsChain (fun i j => (band i).1<(band i).2 ∧
      (band j).contains (band i).2 ∧ (band i).2<(band j).2) := by
  induction chain with
  | finish => exact .singleton _
  | extend starts advances tail ih =>
    have nontrivial := starts.1.trans_lt advances
    cases tail with
    | finish next further _ => exact .cons_cons ⟨nontrivial,next,further⟩ ih
    | extend next further _ => exact .cons_cons ⟨nontrivial,next,further⟩ ih

/-- In the absence of a direction through two endpoints, each
adjacent pair in a blocking chain shares an open interval of
directions reaching both mirror copies. -/
theorem mirror_blocking_chain_strict_overlap {n : ℕ} {o : Point} {M : Fin n → Mirror}
    {lo hi : ℝ} {indices : List (Fin n)}
    (chain : BandChain (fun i => contactBand o (M i) (lo,hi)) lo hi indices)
    (unaligned : ∀ i j, i≠j → ∀ u, lo<u → u<hi →
      ¬ ((left o (M i) u=0 ∨ right o (M i) u=0) ∧
        (left o (M j) u=0 ∨ right o (M j) u=0))) :
    indices.IsChain (fun i j =>
      ∃ u, lo<u ∧ u<hi ∧
        (contactBand o (M i) (lo,hi)).1<u ∧ u<(contactBand o (M i) (lo,hi)).2 ∧
        (contactBand o (M j) (lo,hi)).1<u ∧ u<(contactBand o (M j) (lo,hi)).2) := by
  apply chain.links.imp
  intro i j link
  let a := contactBand o (M i) (lo,hi)
  let b := contactBand o (M j) (lo,hi)
  change a.1<a.2 ∧ b.contains a.2 ∧ a.2<b.2 at link
  obtain ⟨width,connected,advances⟩ := link
  have aLower : lo≤a.1 :=
    (in_contactBand.mp (show a.contains a.1 from ⟨le_rfl,width.le⟩)).1.1
  have bUpper : b.2≤hi :=
    (in_contactBand.mp (show b.contains b.2 from ⟨connected.1.trans advances.le,le_rfl⟩)).1.2
  have bLeft : b.1<a.2 := by
    by_contra! opposite
    have same := le_antisymm opposite connected.1
    have inside : lo<a.2 ∧ a.2<hi := ⟨aLower.trans_lt width,advances.trans_le bUpper⟩
    have separate : i≠j := by
      rintro rfl
      exact (lt_irrefl _) advances
    exact unaligned i j separate a.2 inside.1 inside.2
      ⟨contactBand_edge_aligned inside ⟨width.le,le_rfl⟩ (.inr rfl),
        contactBand_edge_aligned inside connected (.inl same)⟩
  let u := (max a.1 b.1+a.2)/2
  have room : max a.1 b.1<a.2 := max_lt width bLeft
  have before : max a.1 b.1<u := by dsimp [u]; linarith only [room]
  have after : u<a.2 := by dsimp [u]; linarith only [room]
  have aboveA := (le_max_left a.1 b.1).trans_lt before
  have aboveB := (le_max_right a.1 b.1).trans_lt before
  exact ⟨u,aLower.trans_lt aboveA,(after.trans advances).trans_le bUpper,
    aboveA,after,aboveB,after.trans advances⟩

#print axioms mirror_blocking_chain_strict_overlap

/-- For two horizontal mirrors above the chart source, overlapping
launch intervals are exactly radial overlaps. A point on the lower
mirror is compared with its image on the upper support under dilation
about the source. Both points must lie on the actual segments. -/
theorem parallel_bands_overlap_iff {o : Point} {m l : Mirror} {chart : Band} {H K : ℝ}
    (lower : TrapezoidBase.base m H) (upper : TrapezoidBase.base l K)
    (below : o.2<H) (ordered : H<K) :
    (∃ u, (contactBand o m chart).contains u ∧ (contactBand o l chart).contains u) ↔
    ∃ x, o.1<x ∧ (x,H)∈m.closedSegment ∧
      (o.1+((K-o.2)/(H-o.2))*(x-o.1),K)∈l.closedSegment ∧
      chart.contains ((H-o.2)/(x-o.1)) := by
  have atHeight (mirror : Mirror) (Z : ℝ) (line : TrapezoidBase.base mirror Z)
      (above : o.2<Z) {u : ℝ} (up : 0<u) :
      (contactBand o mirror chart).contains u ↔
        chart.contains u ∧ (o.1+(Z-o.2)/u,Z)∈mirror.closedSegment := by
    rw [in_contactBand]
    apply and_congr_right
    intro _
    constructor
    · intro hit
      have bounds := ((ObtuseLeftNearLeftEscape.horizontal_contact_exact line).mp hit).2.2.2
      apply (ObtuseCornerReduction.horizontal_closed line _).mpr
      simpa [ObtuseLeftNearLeftEscape.xAtHeight] using bounds
    · intro landed
      have bounds := (ObtuseCornerReduction.horizontal_closed line _).mp landed
      let r : Ray := ⟨o,(1,u)⟩
      have positive : 0<ObtuseLeftNearLeftEscape.horizontalTime Z r := div_pos (sub_pos.mpr above) up
      have hit : ClosedContact r mirror (ObtuseLeftNearLeftEscape.horizontalTime Z r) :=
        (ObtuseLeftNearLeftEscape.horizontal_contact_exact line).mpr ⟨up.ne',rfl,positive,by simpa [r,ObtuseLeftNearLeftEscape.xAtHeight] using bounds⟩
      have timeEq := (closed_chart_test.mp hit).2.1
      exact timeEq ▸ hit
  have nearPos : 0<H-o.2 := sub_pos.mpr below
  have farAbove : o.2<K := below.trans ordered
  constructor
  · rintro ⟨u,nearHit,farHit⟩
    have contact := (in_contactBand.mp nearHit).2
    have level := ObtuseDirectTipAim.level_at_closed_point lower contact.2.1
    change o.2+time o m u*u=H at level
    have up : 0<u := by
      rcases mul_pos_iff.mp (show 0<time o m u*u by linarith only [below,level]) with good | bad
      · exact good.2
      · exact (contact.1.not_gt bad.1).elim
    let x := o.1+(H-o.2)/u
    have forward : o.1<x := lt_add_of_pos_right _ (div_pos nearPos up)
    have delta : x-o.1=(H-o.2)/u := by dsimp [x]; ring
    have farEq : ((K-o.2)/(H-o.2))*(x-o.1)=(K-o.2)/u := by
      rw [delta]
      field_simp [nearPos.ne',up.ne']
    have slopeEq : (H-o.2)/(x-o.1)=u := by
      rw [delta]
      field_simp [nearPos.ne',up.ne']
    refine ⟨x,forward,((atHeight m H lower below up).mp nearHit).2,?_,?_⟩
    · rw [farEq]
      exact ((atHeight l K upper farAbove up).mp farHit).2
    · rw [slopeEq]
      exact (in_contactBand.mp nearHit).1
  · rintro ⟨x,forward,nearPoint,farPoint,inChart⟩
    let u := (H-o.2)/(x-o.1)
    have forwardPos : 0<x-o.1 := sub_pos.mpr forward
    have up : 0<u := div_pos nearPos forwardPos
    have nearEq : o.1+(H-o.2)/u=x := by
      dsimp [u]
      field_simp [nearPos.ne',forwardPos.ne']
      ring
    have farEq : (K-o.2)/u=((K-o.2)/(H-o.2))*(x-o.1) := by
      dsimp [u]
      field_simp [nearPos.ne',forwardPos.ne']
    refine ⟨u,(atHeight m H lower below up).mpr ⟨inChart,?_⟩,
      (atHeight l K upper farAbove up).mpr ⟨inChart,?_⟩⟩
    · rwa [nearEq]
    · rwa [farEq]

#print axioms parallel_bands_overlap_iff

/-- A strict gap between the lower segment and the upper segment
projected radially back to that height rules out a link between
the two parallel mirrors in a covering chain. -/
theorem parallel_bands_disjoint_of_projected_gap {o : Point} {m l : Mirror} {chart : Band}
    {H K : ℝ} (lower : TrapezoidBase.base m H) (upper : TrapezoidBase.base l K)
    (below : o.2<H) (ordered : H<K)
    (gap : let project := fun x : ℝ => o.1+((H-o.2)/(K-o.2))*(x-o.1)
      max m.startPoint.1 m.endPoint.1<project (min l.startPoint.1 l.endPoint.1) ∨
      project (max l.startPoint.1 l.endPoint.1)<min m.startPoint.1 m.endPoint.1) :
    ∀ u, (contactBand o m chart).contains u → ¬(contactBand o l chart).contains u := by
  intro u nearHit farHit
  obtain ⟨x,_,nearPoint,farPoint,_⟩ :=
    (parallel_bands_overlap_iff lower upper below ordered).mp ⟨u,nearHit,farHit⟩
  let scale := (H-o.2)/(K-o.2)
  let project := fun x : ℝ => o.1+scale*(x-o.1)
  let y := o.1+((K-o.2)/(H-o.2))*(x-o.1)
  have nearRange := (ObtuseCornerReduction.horizontal_closed lower x).mp nearPoint
  have farRange := (ObtuseCornerReduction.horizontal_closed upper y).mp farPoint
  have hPos := sub_pos.mpr below
  have kPos := sub_pos.mpr (below.trans ordered)
  have monotone : Monotone project := by
    intro x y xy
    exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right xy _) (div_nonneg hPos.le kPos.le)) _
  have inverse : project y=x := by
    dsimp [project,scale,y]
    field_simp [hPos.ne',kPos.ne']
    ring
  change max m.startPoint.1 m.endPoint.1<project (min l.startPoint.1 l.endPoint.1) ∨
    project (max l.startPoint.1 l.endPoint.1)<min m.startPoint.1 m.endPoint.1 at gap
  rcases gap with gap | gap
  · have farther := (monotone farRange.1).trans_eq inverse
    exact (gap.trans_le farther).not_ge nearRange.2
  · have nearer := inverse.symm.le.trans (monotone farRange.2)
    exact (nearer.trans_lt gap).not_ge nearRange.1

#print axioms parallel_bands_disjoint_of_projected_gap

/-- Two parallel supports on opposite sides of the source cannot
both be reached by the same forward unfolded ray. This also covers
a support at the source height, where no positive transverse
contact is possible. -/
theorem parallel_bands_disjoint_of_source_between {o : Point} {m l : Mirror}
    {chart : Band} {H K : ℝ}
    (lower : TrapezoidBase.base m H) (upper : TrapezoidBase.base l K)
    (strict : H<K) (between : H≤o.2 ∧ o.2≤K) :
    ∀ u, (contactBand o m chart).contains u → ¬(contactBand o l chart).contains u := by
  intro u low high
  have a := (in_contactBand.mp low).2
  have b := (in_contactBand.mp high).2
  have near := ObtuseDirectTipAim.level_at_closed_point lower a.2.1
  have far := ObtuseDirectTipAim.level_at_closed_point upper b.2.1
  change o.2+time o m u*u=H at near
  change o.2+time o l u*u=K at far
  rcases le_total 0 u with up | down
  · have moves := mul_nonneg a.1.le up
    have equal : H=o.2 := le_antisymm between.1 (by linarith only [near,moves])
    have fixed : time o m u*u=0 := by linarith only [near,equal]
    have zero := (mul_eq_zero.mp fixed).resolve_left a.1.ne'
    rw [zero,mul_zero,add_zero] at far
    exact strict.ne (equal.trans far)
  · have moves := mul_nonpos_of_nonneg_of_nonpos b.1.le down
    have equal : o.2=K := le_antisymm between.2 (by linarith only [far,moves])
    have fixed : time o l u*u=0 := by linarith only [far,equal]
    have zero := (mul_eq_zero.mp fixed).resolve_left b.1.ne'
    rw [zero,mul_zero,add_zero] at near
    exact strict.ne (near.symm.trans equal)

#print axioms parallel_bands_disjoint_of_source_between

/-- If there are at most two remaining bands and neither spans the
reachable interval, their failure to overlap guarantees escape. -/
theorem escape_when_only_disjoint_bands {n : ℕ} {ms : Fin n → Mirror}
    {word before after : List (Fin n)} {o : Point} {lo hi : ℝ} {j P C : Fin n}
    (wide : lo<hi) (last : some j=word.getLast?)
    (disjoint : ∀ i k, i≠k → Disjoint (ms i).closedSegment (ms k).closedSegment)
    (priority : (before++j::after).Perm (List.finRange n))
    (sorted : (before++j::after).Pairwise (fun i k => ∀ u∈Set.Icc lo hi,
      Present o (copy ms word) u i → Present o (copy ms word) u k →
        time o (copy ms word i) u≤time o (copy ms word k) u))
    (reached : ∀ u, lo<u → u<hi → ∃ a, ClosedFollows ms word ⟨o,(1,u)⟩ a)
    (only : ∀ i∈after, i=P ∨ i=C)
    (noOverlap : P∈after → C∈after → ∀ u, lo<u → u<hi →
      (contactBand o (copy ms word P) (lo,hi)).contains u →
      ¬(contactBand o (copy ms word C) (lo,hi)).contains u)
    (noSpans : ∀ i∈after, (contactBand o (copy ms word i) (lo,hi)).contains lo →
      (contactBand o (copy ms word i) (lo,hi)).2<hi) :
    ∃ u, lo<u ∧ u<hi ∧ EscapesWithReflectingTips ms ⟨o,(1,u)⟩ := by
  by_contra! trap
  let band (i : Fin n) := contactBand o (copy ms word i) (lo,hi)
  obtain ⟨chain,_,members,witness⟩ :=
    blocking_chain_after_prefix wide last disjoint priority sorted reached trap
  cases witness with
  | @finish _ _ i starts _ ends =>
    exact (noSpans i (members i (by simp)) starts).not_ge ends
  | @extend _ _ i tail starts beyond rest =>
    have iAfter := members i (by simp)
    have hiI : (band i).2<hi := noSpans i iAfter starts
    have cannotLink (k : Fin n) (kTail : k∈tail)
        (linked : (band k).contains (band i).2) (further : (band i).2<(band k).2) : False := by
      have kAfter := members k (List.mem_cons_of_mem _ kTail)
      have inFirst : (band i).contains (band i).2 := ⟨starts.1.trans starts.2,le_rfl⟩
      have distinct : i≠k := by rintro rfl; exact (lt_irrefl _) further
      rcases only i iAfter with rfl | rfl <;> rcases only k kAfter with rfl | rfl
      · exact distinct rfl
      · exact noOverlap iAfter kAfter _ beyond hiI inFirst linked
      · exact noOverlap kAfter iAfter _ beyond hiI linked inFirst
      · exact distinct rfl
    cases rest with
    | finish linked advances _ => exact cannotLink _ (by simp) linked advances
    | extend linked advances _ => exact cannotLink _ (by simp) linked advances

#print axioms escape_when_only_disjoint_bands

#print axioms physical_contact_iff_after
#print axioms escape_after_prefix_of_band_gap
#print axioms escape_after_prefix_of_width_lt

#print axioms in_contactBand
#print axioms width_le_of_covered
#print axioms gap_of_width_lt

end OMA.S_mo_286155.ObtuseEscapeBands
