import ObtuseDeepShortLeft
import MirrorJointClearEscape

namespace OMA.S_mo_286155.ObtuseLongApexEscape

open TrapezoidBase ObtuseWedgePhase MirrorInteriorLeg MirrorTipConventions MirrorEndpointEvents
open MirrorClearPath MirrorEndpointPerturbation MirrorEscapeStability MirrorWordAvoidance
open ObtuseReflectingEndpointNeighborhood ObtuseDirectTipAim MirrorBelowExtension
open ObtuseApexEscapeFan (height_range)
open ObtuseDirectTipEscape (tilted_closed)
open ObtuseDeepTraceExample (ranges source source_clear_of_faces covered_endpoints)
open ObtuseDeepShortLeft MirrorJointClearEscape
open ReflectingBranchCertificate (Face Bounds ContactRange QRay point)
open ReflectingItineraryCertificate

def longRanges (i : Fin 4) : ContactRange :=
  match i.val with
  | 0 => ⟨.tilt (-9),⟨none,none⟩,some (-1/50,91/100)⟩
  | 1 => ⟨.tilt 8,⟨none,none⟩,none⟩
  | 2 => ⟨.flat 1,⟨none,none⟩,some (-41/5,-19/4)⟩
  | _ => ranges 3

def longWord : List (Fin 4) := (List.replicate 13 [0,2]).flatten ++ [0]

def longApexSlope : ℚ := -5420278501769928722912912/316306798957910404923645

private def longAim : QRay := ⟨(686/125,49/50),(longApexSlope,-1)⟩
private def longFinish : QRay := itineraryEnd longRanges longWord longAim

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : checkInteriorItinerary longRanges longWord longAim=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem heights : checkHeightCeiling longRanges 1 longWord longAim=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem exit_state :
    longFinish.real.origin=(0,0) ∧
      longFinish.real.direction.2<0 ∧
      0<longFinish.real.direction.1 ∧ 0<sideValue (-9) longFinish.real.direction := by
  have atOrigin : longFinish.origin=(0,0) := by decide +kernel
  have signs : longFinish.direction.2<0 ∧ 0<longFinish.direction.1 ∧
      0<longFinish.direction.1+9*longFinish.direction.2 := by decide +kernel
  refine ⟨?_,?_,?_,?_⟩
  · change point longFinish.origin=(0,0)
    rw [atOrigin]
    simp [point]
  · change (longFinish.direction.2:ℝ)<0
    exact_mod_cast signs.1
  · change (0:ℝ)<(longFinish.direction.1:ℝ)
    exact_mod_cast signs.2.1
  · change 0<(longFinish.direction.1:ℝ)-(-9)*(longFinish.direction.2:ℝ)
    rw [neg_mul,sub_neg_eq_add]
    exact_mod_cast signs.2.2

theorem clear_southeast_from_apex {ms : Fin 4 → Mirror} {K : ℝ} {r : Ray}
    (geo : Layout ms (-9) 8 1 K) (atApex : r.origin=(0,0))
    (down : r.direction.2<0) (east : 0<r.direction.1)
    (away : 0<sideValue (-9) r.direction) :
    ∀ i t, ¬ClosedContact r (ms i) t := by
  intro i t hit
  let z := advance r.origin r.direction t
  have below : z.2<0 := by
    change r.origin.2+t*r.direction.2<0
    rw [atApex,Prod.snd,zero_add]
    exact mul_neg_of_pos_of_neg hit.1 down
  have right : 0<z.1 := by
    change 0<r.origin.1+t*r.direction.1
    rw [atApex,Prod.fst,zero_add]
    exact mul_pos hit.1 east
  rcases index_values i with rfl | rfl | rfl | rfl
  · have line := side_at_closed_point geo.left hit.2.1
    rw [sideValue_advance,atApex] at line
    have zero : sideValue (-9) (0,0)=0 := by simp [sideValue]
    rw [zero,zero_add] at line
    exact (mul_pos hit.1 away).ne' line
  · have onRight : z.1=8*z.2 := sub_eq_zero.mp (side_at_closed_point geo.right hit.2.1)
    exact right.not_gt (onRight.symm ▸ mul_neg_of_pos_of_neg (by norm_num : (0:ℝ)<8) below)
  · exact below.not_ge ((level_at_closed_point geo.near hit.2.1).symm ▸ zero_le_one)
  · exact below.not_ge ((level_at_closed_point geo.far hit.2.1).symm ▸ zero_le_one.trans geo.heights.le)

private theorem counted_clear {n : ℕ} {ms : Fin n → Mirror}
    {start a : Ray} {w : List (Fin n)} {count : ℕ}
    (path : CountedTipPrefix ms start w a count) (zero : count=0) :
    ClearPrefix ms start w a := by
  induction path with
  | nil => exact .nil
  | interior _ first hit ih =>
    refine .next (ih zero) ⟨hit,fun j s early inner => first.2 j s early (closed_contact_of_hit inner)⟩ ?_
    intro j s positive early across member
    exact first.2 j s early ⟨positive,member,sub_ne_zero.mpr across⟩
  | tip _ _ _ _ => omega

/-- A second apex route ends with a descending southeast ray after
twenty-seven interior reflections. Its right and upper mirrors may
have arbitrary extents, with the upper height any real number above one. -/
theorem twenty_seven_reflection_escape_interval {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K) (fits : ∀ i, i≠3 → (longRanges i).Fits (ms i))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    HoldsNear (-1) (fun v => ∃ a,
      ClearPrefix ms ⟨source,((longApexSlope:ℝ),v)⟩ longWord a ∧
        (∀ j t, ¬ClosedContact a (ms j) t) ∧
        EscapesWithReflectingTips ms ⟨source,((longApexSlope:ℝ),v)⟩ ∧
        Escapes ms ⟨source,((longApexSlope:ℝ),v)⟩) := by
  have bounds (i : Fin 4) (active : i≠3) {lo hi : ℚ} (tag : (longRanges i).required=some (lo,hi)) :
      min ((longRanges i).face.coordReal (ms i).startPoint)
          ((longRanges i).face.coordReal (ms i).endPoint)≤(lo:ℝ) ∧
        (hi:ℝ)≤max ((longRanges i).face.coordReal (ms i).startPoint)
          ((longRanges i).face.coordReal (ms i).endPoint) := by
    apply covered_endpoints (fits i active) tag
    rcases index_values i with rfl | rfl | rfl | rfl <;>
      first | exact (active rfl).elim | norm_num [longRanges] at tag
    all_goals obtain ⟨rfl,rfl⟩ := tag
    all_goals norm_num
  have avoided : (3 : Fin 4)∉longWord := by decide
  have prefixPath := extend_of_checkInteriorItinerary_below geo.far (by exact_mod_cast geo.heights)
    fits bounds longWord longAim avoided checked heights CountedTipPrefix.nil
  have start : longAim.real=⟨source,((longApexSlope:ℝ),-1)⟩ := by
    norm_num [longAim,QRay.real,point,source]
  have trace : ClearPrefix ms ⟨source,((longApexSlope:ℝ),-1)⟩ longWord longFinish.real := by
    rw [start] at prefixPath
    have path : CountedTipPrefix ms ⟨source,((longApexSlope:ℝ),-1)⟩ longWord longFinish.real 0 :=
      by simpa only [longFinish,List.nil_append] using prefixPath
    exact counted_clear path rfl
  have lines (i : Fin 4) (active : i≠3) : (ranges i).face.fits (ms i) := by
    rcases index_values i with rfl | rfl | rfl | rfl
    · simpa [ranges,Face.fits] using geo.left
    · simpa [ranges,Face.fits] using geo.right
    · simpa [ranges,Face.fits] using geo.near
    · exact (active rfl).elim
  obtain ⟨apex,down,east,away⟩ := exit_state
  exact both_escape_near_clear_path (by norm_num [longApexSlope])
    (source_clear_of_faces geo.heights lines geo.far) disjoint trace
    (clear_southeast_from_apex geo apex down east away)

#print axioms twenty_seven_reflection_escape_interval

private theorem source_clear {ms : Fin 4 → Mirror} {K : ℝ} (geo : Layout ms (-9) 8 1 K) :
    ∀ i, source∉(ms i).closedSegment := by
  apply source_clear_of_faces geo.heights _ geo.far
  intro i active
  rcases index_values i with rfl | rfl | rfl | rfl
  · simpa [ranges,Face.fits] using geo.left
  · simpa [ranges,Face.fits] using geo.right
  · simpa [ranges,Face.fits] using geo.near
  · exact (active rfl).elim

private theorem long_fits {ms : Fin 4 → Mirror} {K : ℝ} (geo : Layout ms (-9) 8 1 K)
    (left : ∀ y∈Set.Icc (-1/50:ℝ) (91/100), ((-9)*y,y)∈(ms 0).closedSegment)
    (lower : ∀ x∈Set.Icc (-41/5:ℝ) (-19/4), (x,1)∈(ms 2).closedSegment) :
    ∀ j, j≠3 → (longRanges j).Fits (ms j) := by
  intro j active
  rcases index_values j with rfl | rfl | rfl | rfl
  · refine ⟨by simpa [longRanges,Face.fits] using geo.left,?_,?_⟩
    · simp [longRanges,Bounds.containsReal]
    · intro lo hi tag z on after before
      norm_num [longRanges] at tag
      obtain ⟨rfl,rfl⟩ := tag
      have atLine : z.1=(-9)*z.2 := sub_eq_zero.mp (by
        simpa [longRanges,Face.signedReal,sideValue] using on)
      have here := left z.2 ⟨by simpa [longRanges,Face.coordReal,neg_div,one_div] using after,
        by simpa [longRanges,Face.coordReal] using before⟩
      exact (show z=((-9)*z.2,z.2) from Prod.ext atLine rfl).symm ▸ here
  · refine ⟨by simpa [longRanges,Face.fits] using geo.right,?_,?_⟩
    · simp [longRanges,Bounds.containsReal]
    · intro lo hi tag
      simp [longRanges] at tag
  · refine ⟨by simpa [longRanges,Face.fits] using geo.near,?_,?_⟩
    · simp [longRanges,Bounds.containsReal]
    · intro lo hi tag z on after before
      norm_num [longRanges] at tag
      obtain ⟨rfl,rfl⟩ := tag
      have level : z.2=1 := by simpa [longRanges,Face.signedReal,sub_eq_zero] using on
      have here := lower z.1 ⟨by simpa [longRanges,Face.coordReal,neg_div] using after,
        by simpa [longRanges,Face.coordReal,neg_div] using before⟩
      exact (show z=(z.1,1) from Prod.ext rfl level).symm ▸ here
  · exact (active rfl).elim

/-- Coverage farther west on the lower mirror also guarantees an open
escape interval, with arbitrary lengths on the other three mirrors. -/
theorem common_interval_with_western_lower_coverage {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K)
    (lower : ∀ x∈Set.Icc (-41/5:ℝ) (-19/4), (x,1)∈(ms 2).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨source,(h,h*v)⟩ ∧ Escapes ms ⟨source,(h,h*v)⟩) := by
  have outside := source_clear geo
  by_cases gap : ∃ z : ℝ, 0<z ∧ z≤91/100 ∧ ((-9)*z,z)∉(ms 0).closedSegment
  · obtain ⟨z,positive,low,miss⟩ := gap
    obtain ⟨s,near⟩ := common_interval_of_missing_left_any_right geo (by norm_num) (by norm_num)
      (by norm_num [source]) (by norm_num [source]) (by norm_num [source]) (by norm_num [source])
      positive (low.trans_lt (by norm_num [source])) (by norm_num [source]) outside disjoint miss
    exact ⟨-1,s,by norm_num,by simpa only [neg_one_mul,source] using near⟩
  have covered (z : ℝ) (pos : 0<z) (low : z≤91/100) : ((-9)*z,z)∈(ms 0).closedSegment := by
    by_contra miss
    exact gap ⟨z,pos,low,miss⟩
  let bottom := min (ms 0).startPoint.2 (ms 0).endPoint.2
  let top := max (ms 0).startPoint.2 (ms 0).endPoint.2
  have tall : (91/100:ℝ)≤top := (height_range (covered (91/100) (by norm_num) le_rfl)).2
  have enough : (4/5:ℝ)≤top := (by norm_num : (4/5:ℝ)≤91/100).trans tall
  have apex : bottom≤0 := by
    by_contra! positive
    let z := min (bottom/2) (2/5)
    have zPos : 0<z := lt_min (half_pos positive) (by norm_num)
    have zLow : z≤91/100 := (min_le_right _ _).trans (by norm_num)
    have before : z<bottom := (min_le_left _ _).trans_lt (half_lt_self positive)
    exact before.not_ge (height_range (covered z zPos zLow)).1
  by_cases rightAbove : 0≤min (ms 1).startPoint.2 (ms 1).endPoint.2
  · let longer := Function.update ms 0 (lowerExtension (ms 0) enough)
    have same (i : Fin 4) (other : i≠0) : longer i=ms i := Function.update_of_ne other _ _
    have line : side (longer 0) (-9) 0 := by
      simp only [longer,Function.update_self]
      constructor <;> simp [lowerExtension]
    have longGeo : Layout longer (-9) 8 1 K :=
      ⟨line,(same 1 (by decide)).symm ▸ geo.right,(same 2 (by decide)).symm ▸ geo.near,
        (same 3 (by decide)).symm ▸ geo.far,geo.heights⟩
    have order : min bottom (-1/50)<top :=
      (min_le_right _ _).trans_lt ((by norm_num : (-1/50:ℝ)<4/5).trans_le enough)
    have lo : min (longer 0).startPoint.2 (longer 0).endPoint.2=min bottom (-1/50) := by
      simpa only [longer,Function.update_self,lowerExtension] using min_eq_left order.le
    have hi : max (longer 0).startPoint.2 (longer 0).endPoint.2=top := by
      simpa only [longer,Function.update_self,lowerExtension] using max_eq_right order.le
    have contains : (ms 0).closedSegment ⊆ (longer 0).closedSegment := by
      intro z hit
      have height := height_range hit
      apply member_at_height line (side_at_closed_point geo.left hit)
      · rw [lo]
        exact (min_le_left _ _).trans height.1
      · rw [hi]
        exact height.2
    have removed (z : Point) (hit : z∈(longer 0).closedSegment)
        (miss : z∉(ms 0).closedSegment) : z.2<0 := by
      by_contra! high
      exact miss (member_at_height geo.left (side_at_closed_point line hit)
        (apex.trans high) (by simpa only [hi] using (height_range hit).2))
    have above (j : Fin 4) (other : j≠0) (z : Point) (hit : z∈(ms j).closedSegment) : 0≤z.2 := by
      rcases index_values j with rfl | rfl | rfl | rfl
      · exact (other rfl).elim
      · exact rightAbove.trans (height_range hit).1
      · rw [level_at_closed_point geo.near hit]
        norm_num
      · rw [level_at_closed_point geo.far hit]
        exact zero_le_one.trans geo.heights.le
    have longDisjoint (i j : Fin 4) (different : i≠j) :
        Disjoint (longer i).closedSegment (longer j).closedSegment := by
      have withLeft (k : Fin 4) (other : k≠0) :
          Disjoint (longer 0).closedSegment (longer k).closedSegment := by
        apply Set.disjoint_left.mpr
        intro z onLeft onOther
        rw [same k other] at onOther
        by_cases old : z∈(ms 0).closedSegment
        · exact Set.disjoint_left.mp (disjoint 0 k other.symm) old onOther
        · exact (removed z onLeft old).not_ge (above k other z onOther)
      by_cases leftI : i=0
      · subst i
        exact withLeft j different.symm
      by_cases leftJ : j=0
      · subst j
        exact (withLeft i leftI).symm
      exact (same i leftI).symm ▸ (same j leftJ).symm ▸ disjoint i j different
    have extensionCoverage : ∀ y∈Set.Icc (-1/50:ℝ) (91/100), ((-9)*y,y)∈(longer 0).closedSegment := by
      intro y hy
      apply tilted_closed line
      · rw [lo]
        exact (min_le_right _ _).trans hy.1
      · rw [hi]
        exact hy.2.trans tall
    have capCoverage : ∀ x∈Set.Icc (-41/5:ℝ) (-19/4), (x,1)∈(longer 2).closedSegment :=
      fun x hx => (same 2 (by decide)).symm ▸ lower x hx
    obtain ⟨δ,pos,near⟩ := twenty_seven_reflection_escape_interval longGeo
      (long_fits longGeo extensionCoverage capCoverage) longDisjoint
    let h : ℝ := longApexSlope
    have axis : h≠0 := by norm_num [h,longApexSlope]
    obtain ⟨v,loV,hiV,regular⟩ := avoid_finite_lists
      (fun n => (endpointSlopes ms source n).map (fun s => h*s)) (-1-δ) (-1+δ)
      (by linarith only [pos])
    have close : |v-(-1)|<δ := abs_lt.mpr ⟨by linarith only [loV],by linarith only [hiV]⟩
    obtain ⟨_,_,_,escape,_⟩ := near v close
    have shorter : EscapesWithReflectingTips ms ⟨source,(h,v)⟩ :=
      escape_after_retracting_below_mirrors geo.left line same contains removed above
        (by norm_num [source]) escape
    have angleEq : h*(v/h)=v := by rw [mul_comm,div_mul_cancel₀ _ axis]
    have avoids (n : ℕ) : v/h∉endpointSlopes ms source n :=
      fun member => regular n (List.mem_map.mpr ⟨v/h,member,angleEq⟩)
    refine ⟨h,v/h,axis,regular_escape_gives_common_interval axis avoids outside disjoint (.inl ?_)⟩
    rwa [angleEq]
  · have rightBelow : max (ms 1).startPoint.2 (ms 1).endPoint.2<0 := by
      by_contra! across
      have leftApex : (0,0)∈(ms 0).closedSegment := by
        simpa using tilted_closed geo.left apex ((by norm_num : (0:ℝ)≤91/100).trans tall)
      have rightApex : (0,0)∈(ms 1).closedSegment := by
        simpa using tilted_closed geo.right (le_of_not_ge rightAbove) across
      exact Set.disjoint_left.mp (disjoint 0 1 (by decide)) leftApex rightApex
    have below (z : Point) (hit : z∈(ms 1).closedSegment) : z.2<0 :=
      (height_range hit).2.trans_lt rightBelow
    exact ⟨9+1,-1/(9+1),by norm_num,common_interval_of_right_below_apex geo
      (by norm_num) (by norm_num) (by norm_num [source]) (by norm_num [source]) (by norm_num [source])
      below outside disjoint⟩

/-- The two apex routes give different sufficient lower spans. Every
layout in either family has an open source neighborhood and a common
interval of directions with a fixed clear reflection sequence. -/
theorem escape_region_with_either_lower_span {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K)
    (lower : (∀ x∈Set.Icc (-7:ℝ) (-27/10), (x,1)∈(ms 2).closedSegment) ∨
      (∀ x∈Set.Icc (-41/5:ℝ) (-19/4), (x,1)∈(ms 2).closedSegment))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ (h u δ ε : ℝ) (word : List (Fin 4)), h≠0 ∧ 0<δ ∧ 0<ε ∧
      ∀ p v, MirrorSeparation.distance p source<δ → |v-u|<ε → ∃ a,
        ClearPrefix ms ⟨p,(h,h*v)⟩ word a ∧ (∀ j t, ¬ClosedContact a (ms j) t) ∧
        EscapesWithReflectingTips ms ⟨p,(h,h*v)⟩ ∧ Escapes ms ⟨p,(h,h*v)⟩ := by
  have common : ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨source,(h,h*v)⟩ ∧ Escapes ms ⟨source,(h,h*v)⟩) :=
    lower.elim (fun l => common_interval_with_lower_coverage geo l disjoint)
      (fun l => common_interval_with_western_lower_coverage geo l disjoint)
  obtain ⟨h,s,axis,interval⟩ := common
  obtain ⟨u,δ,ε,word,pos,angular,near⟩ :=
    common_interval_stable_jointly axis (source_clear geo) disjoint interval
  exact ⟨h,u,δ,ε,word,axis,pos,angular,near⟩

#print axioms common_interval_with_western_lower_coverage
#print axioms escape_region_with_either_lower_span

end OMA.S_mo_286155.ObtuseLongApexEscape
