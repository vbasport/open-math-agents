import RationalContactTrace
import MirrorInteriorLeg
import ObtuseUpperLeftDeparture
import ObtuseCapTipHandoff

namespace OMA.S_mo_286155.ObtuseDeepTraceExample

open TrapezoidBase ObtuseWedgePhase MirrorInteriorLeg ObtuseDirectTipAim
open ObtuseApexEscapeFan (height_range)
open ObtuseDirectTipEscape (tilted_closed)
open MirrorTipConventions MirrorClearPath MirrorEndpointEvents MirrorEndpointPerturbation
open ObtuseReflectingEndpointNeighborhood ObtuseReachableSteepReturn
open ReflectingBranchCertificate (Face Bounds ContactRange QRay point)
open ReflectingItineraryCertificate RationalContactTrace
open RaySegmentTest (orient toward crossing_iff)
open ObtuseUpperLeftDeparture

@[simp] private theorem fin_three : (3 : Fin 4).val = 3 := rfl

/-- Possible and required extents for the twenty-five-reflection route. -/
def ranges (i : Fin 4) : ContactRange :=
  match i.val with
  | 0 => ⟨.tilt (-9),⟨none,none⟩,some (-1/50,4/5)⟩
  | 1 => ⟨.tilt 8,⟨some (1/100),none⟩,none⟩
  | 2 => ⟨.flat 1,⟨some (-9),some 8⟩,some (-7,-27/10)⟩
  | _ => ⟨.flat 7,⟨none,some 56⟩,none⟩

noncomputable def mirrors (i : Fin 4) : Mirror :=
  match i.val with
  | 0 => ⟨(9,-1),(-72,8),by norm_num⟩
  | 1 => ⟨(1/5,1/40),(64,8),by norm_num⟩
  | 2 => ⟨(-899/100,1),(799/100,1),by norm_num⟩
  | _ => ⟨(-6299/100,7),(5599/100,7),by norm_num⟩

noncomputable def source : Point := (686/125,49/50)

def launch : QRay := ⟨(686/125,49/50),(-69/10,-1)⟩

def word : List (Fin 4) := (List.replicate 12 [0,2]).flatten ++ [0]

private theorem launch_real : launch.real = ⟨source,(-69/10,-1)⟩ := by
  norm_num [launch,QRay.real,point,source]

theorem word_length : word.length = 25 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem route_found : escapeWord ranges 25 launch = some word := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interior_checked : checkInteriorItinerary ranges word launch = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem heights_checked : checkHeightCeiling ranges 1 word launch = true := by decide +kernel

private def terminal : QRay := itineraryEnd ranges word launch

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem terminal_rightward :
    0<terminal.real.origin.1-8*terminal.real.origin.2 ∧
      0<terminal.real.direction.1-8*terminal.real.direction.2 := by
  have exactSigns : 0<terminal.origin.1-8*terminal.origin.2 ∧
      0<terminal.direction.1-8*terminal.direction.2 := by decide +kernel
  change 0<(terminal.origin.1:ℝ)-8*(terminal.origin.2:ℝ) ∧
    0<(terminal.direction.1:ℝ)-8*(terminal.direction.2:ℝ)
  exact_mod_cast exactSigns

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem terminal_rises : 0<terminal.real.direction.2 := by
  have exactSign : 0<terminal.direction.2 := by decide +kernel
  change 0<(terminal.direction.2:ℝ)
  exact_mod_cast exactSign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem terminal_below_left : sideValue (-9) terminal.real.origin=0 ∧ terminal.real.origin.2<0 := by
  have signs : terminal.origin.1+9*terminal.origin.2=0 ∧ terminal.origin.2<0 := by decide +kernel
  change (terminal.origin.1:ℝ)-(-9)*(terminal.origin.2:ℝ)=0 ∧ (terminal.origin.2:ℝ)<0
  constructor
  · rw [neg_mul,sub_neg_eq_add]
    exact_mod_cast signs.1
  · exact_mod_cast signs.2

private theorem terminal_east {t : ℝ} (forward : 0≤t) :
    0<(advance terminal.real.origin terminal.real.direction t).1-
      8*(advance terminal.real.origin terminal.real.direction t).2 := by
  dsimp only [advance]
  linarith only [mul_nonneg forward terminal_rightward.2.le,terminal_rightward.1]

private theorem in_segment_iff {f : Face} {m : Mirror} (line : f.fits m) (z : Point) :
    z ∈ m.closedSegment ↔ f.signedReal z = 0 ∧
      min (f.coordReal m.startPoint) (f.coordReal m.endPoint) ≤ f.coordReal z ∧
      f.coordReal z ≤ max (f.coordReal m.startPoint) (f.coordReal m.endPoint) := by
  cases f with
  | tilt p =>
    constructor
    · intro contact
      exact ⟨side_at_closed_point line contact,height_range contact⟩
    · rintro ⟨onLine,lo,hi⟩
      have point := tilted_closed line lo hi
      change z.1-(p:ℝ)*z.2 = 0 at onLine
      change ((p:ℝ)*z.2,z.2) ∈ m.closedSegment at point
      rw [←sub_eq_zero.mp onLine] at point
      simpa only [Prod.eta] using point
  | flat y =>
    constructor
    · intro contact
      have level := level_at_closed_point line contact
      refine ⟨sub_eq_zero.mpr level,?_⟩
      apply (ObtuseCornerReduction.horizontal_closed line z.1).mp
      rw [←level,Prod.eta]
      exact contact
    · rintro ⟨onLine,lo,hi⟩
      have point := (ObtuseCornerReduction.horizontal_closed line z.1).mpr ⟨lo,hi⟩
      change z.2-(y:ℝ) = 0 at onLine
      rw [←sub_eq_zero.mp onLine] at point
      simpa only [Prod.eta] using point

private noncomputable def atCoordinate (f : Face) (u : ℝ) : Point :=
  match f with
  | .tilt p => ((p:ℝ)*u,u)
  | .flat h => (u,h)

private theorem at_coordinate (f : Face) (u : ℝ) : f.coordReal (atCoordinate f u) = u := by
  cases f <;> rfl

private theorem signed_at_coordinate (f : Face) (u : ℝ) : f.signedReal (atCoordinate f u) = 0 := by
  cases f <;> simp [Face.signedReal,atCoordinate,sideValue]

/-- A required coordinate range lies within the mirror's endpoint coordinates. -/
theorem covered_endpoints {c : ContactRange} {m : Mirror} (fits : c.Fits m)
    {lo hi : ℚ} (tag : c.required = some (lo,hi)) (width : lo ≤ hi) :
    min (c.face.coordReal m.startPoint) (c.face.coordReal m.endPoint) ≤ (lo:ℝ) ∧
      (hi:ℝ) ≤ max (c.face.coordReal m.startPoint) (c.face.coordReal m.endPoint) := by
  have ordered : (lo:ℝ) ≤ (hi:ℝ) := by exact_mod_cast width
  have low := fits.coverage tag (atCoordinate c.face lo) (signed_at_coordinate _ _)
    (by rw [at_coordinate]) (by simpa only [at_coordinate] using ordered)
  have high := fits.coverage tag (atCoordinate c.face hi) (signed_at_coordinate _ _)
    (by simpa only [at_coordinate] using ordered) (by rw [at_coordinate])
  exact ⟨by simpa only [at_coordinate] using ((in_segment_iff fits.line _).mp low).2.1,
    by simpa only [at_coordinate] using ((in_segment_iff fits.line _).mp high).2.2⟩

theorem trace_for_extents {ms : Fin 4 → Mirror} (fits : ∀ j, (ranges j).Fits (ms j))
    (disjoint : ∀ i j, i ≠ j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    contactTrace ms source (-69/10) 26 = word :=
  contact_trace_of_escape_word fits disjoint launch_real route_found (by rw [word_length]; decide)

/-- The source is off all four supporting lines at every upper height. -/
theorem source_clear_of_faces {ms : Fin 4 → Mirror} {K : ℝ} (higher : 1<K)
    (lines : ∀ j, j≠3 → (ranges j).face.fits (ms j)) (far : base (ms 3) K) (i : Fin 4) :
    source ∉ (ms i).closedSegment := by
  intro hit
  by_cases last : i=3
  · subst i
    have onFar := level_at_closed_point far hit
    norm_num [source] at onFar
    linarith only [higher,onFar]
  · have onLine := ((in_segment_iff (lines i last) source).mp hit).1
    rcases index_values i with rfl | rfl | rfl | rfl <;>
      first | exact last rfl | norm_num [ranges,Face.signedReal,sideValue,source] at onLine

private theorem source_clear {ms : Fin 4 → Mirror} {K : ℝ} (higher : 1<K)
    (fits : ∀ j, j≠3 → (ranges j).Fits (ms j)) (far : base (ms 3) K) (i : Fin 4) :
    source ∉ (ms i).closedSegment := source_clear_of_faces higher (fun j active => (fits j active).line) far i

private theorem lower_route {ms : Fin 4 → Mirror} {K : ℝ} (higher : 1<K)
    (fits : ∀ j, j≠3 → (ranges j).Fits (ms j)) (far : base (ms 3) K) :
    CountedTipPrefix ms ⟨source,(-69/10,-1)⟩ word terminal.real 0 := by
  have contained (i : Fin 4) (active : i≠3) {lo hi : ℚ} (tag : (ranges i).required=some (lo,hi)) := by
    apply covered_endpoints (fits i active) tag
    rcases index_values i with rfl | rfl | rfl | rfl <;> norm_num [ranges] at tag
    all_goals obtain ⟨rfl,rfl⟩ := tag <;> norm_num
  have route := extend_of_checkInteriorItinerary_below far (by exact_mod_cast higher)
    fits contained word launch (by decide) interior_checked heights_checked CountedTipPrefix.nil
  rw [launch_real] at route
  simpa only [terminal,List.nil_append] using route

private theorem terminal_clear_below {ms : Fin 4 → Mirror} (fits : ∀ j, j≠3 → (ranges j).Fits (ms j))
    {i : Fin 4} (active : i≠3) (t : ℝ) : ¬ClosedContact terminal.real (ms i) t := by
  apply no_contact_at_of_check (fits i active) _ t
  have noPossible := (List.all_eq_true.mp (escape_word_checks route_found).2.2) i (List.mem_finRange i)
  simpa [terminal] using noPossible

/-- The same twenty-five reflections work at every upper height above one.
The upper mirror can extend arbitrarily far to the left. Its right endpoint
must lie on or to the left of the right tilted support. -/
theorem interval_for_every_upper_height {ms : Fin 4 → Mirror} {K : ℝ} (higher : 1<K)
    (fits : ∀ j, j≠3 → (ranges j).Fits (ms j)) (far : base (ms 3) K)
    (east : ∀ z∈(ms 3).closedSegment, z.1≤8*K)
    (disjoint : ∀ i j, i ≠ j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    HoldsNear (-1) (fun v => ∃ a, ClearPrefix ms ⟨source,(-69/10,v)⟩ word a ∧
      (∀ j t, ¬ClosedContact a (ms j) t) ∧ EscapesWithReflectingTips ms ⟨source,(-69/10,v)⟩ ∧
      Escapes ms ⟨source,(-69/10,v)⟩) := by
  have clear (i : Fin 4) (t : ℝ) : ¬ClosedContact terminal.real (ms i) t := by
    by_cases last : i=3
    · subst i
      intro hit
      let z := advance terminal.real.origin terminal.real.direction t
      have level : z.2=K := level_at_closed_point far hit.2.1
      have bound := east z hit.2.1
      rw [←level] at bound
      have side : 0<z.1-8*z.2 := terminal_east hit.1.le
      linarith only [side,bound]
    · exact terminal_clear_below fits last t
  obtain ⟨signs,length,_,near⟩ := endpoint_constraints_for_escape (by norm_num)
    (source_clear higher fits far) disjoint (lower_route higher fits far) clear
  have empty : signs = [] := List.length_eq_zero_iff.mp length
  subst signs
  exact near.imp (fun _ rules => rules.2.mp (by simp))

private theorem clear_after_upper {ms : Fin 4 → Mirror} {K t : ℝ} (higher : 1<K)
    (fits : ∀ j, j≠3 → (ranges j).Fits (ms j)) (far : base (ms 3) K)
    (floor : ∀ z∈(ms 0).closedSegment, -16*K≤z.2)
    (hitUpper : ClosedContact terminal.real (ms 3) t) :
    ∀ i s, ¬ClosedContact (afterHit terminal.real (ms 3) t) (ms i) s := by
  let atFar := advance terminal.real.origin terminal.real.direction t
  have level : atFar.2=K := level_at_closed_point far hitUpper.2.1
  have east : 8*K<atFar.1 := by
    have positive : 0<atFar.1-8*atFar.2 := terminal_east hitUpper.1.le
    linarith only [level,positive]
  have bounce := reflected_base far terminal.real.direction.1 terminal.real.direction.2
  rw [Prod.eta] at bounce
  intro i s hit
  let z := advance (afterHit terminal.real (ms 3) t).origin
    (afterHit terminal.real (ms 3) t).direction s
  have yAt : z.2=K-s*terminal.real.direction.2 := by
    change atFar.2+s*(reflected (ms 3) terminal.real.direction).2=_
    rw [bounce,level]
    dsimp only
    ring
  have xAt : z.1=atFar.1+s*terminal.real.direction.1 := by
    change atFar.1+s*(reflected (ms 3) terminal.real.direction).1=_
    rw [bounce]
  have yBelow : z.2<K := by linarith only [yAt,mul_pos hit.1 terminal_rises]
  have xBeyond : 16*K-8*z.2<z.1 := by
    have faster : 8*terminal.real.direction.2<terminal.real.direction.1 := by
      linarith only [terminal_rightward.2]
    linarith only [yAt,xAt,east,mul_lt_mul_of_pos_left faster hit.1]
  rcases index_values i with rfl | rfl | rfl | rfl
  · have left : side (ms 0) (-9) 0 := by simpa [ranges,Face.fits] using (fits 0 (by decide)).line
    have line := side_at_closed_point left hit.2.1
    change z.1-(-9)*z.2=0 at line
    linarith only [line,xBeyond,floor z hit.2.1]
  · have right : side (ms 1) 8 0 := by simpa [ranges,Face.fits] using (fits 1 (by decide)).line
    have line := side_at_closed_point right hit.2.1
    change z.1-8*z.2=0 at line
    linarith only [line,xBeyond,yBelow]
  · have range := ((fits 2 (by decide)).limits z hit.2.1).2
    have cap : z.1≤8 := by simpa [ranges,Face.coordReal] using range 8 rfl
    linarith only [cap,xBeyond,yBelow,higher]
  · exact yBelow.ne (level_at_closed_point far hit.2.1)

private theorem interval_of_route {ms : Fin 4 → Mirror} {route : List (Fin 4)} {a : Ray} {count : ℕ}
    (outside : ∀ i, source∉(ms i).closedSegment)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (path : CountedTipPrefix ms ⟨source,(-69/10,-1)⟩ route a count) (few : count≤1)
    (clear : ∀ i t, ¬ClosedContact a (ms i) t) :
    ∃ lo hi : ℝ, lo<hi ∧ ∀ v∈Set.Ioo lo hi, ∃ b,
      ClearPrefix ms ⟨source,(-69/10,v)⟩ route b ∧ (∀ j t, ¬ClosedContact b (ms j) t) ∧
      EscapesWithReflectingTips ms ⟨source,(-69/10,v)⟩ ∧ Escapes ms ⟨source,(-69/10,v)⟩ := by
  obtain ⟨sign,nonzero,δ,positive,near⟩ := escape_with_one_tip_has_open_interval (by norm_num)
    outside disjoint path few clear
  rcases lt_or_gt_of_ne nonzero with neg | pos
  · refine ⟨-1-δ,-1,by linarith only [positive],fun v inside => near v ?_ ?_⟩
    · exact abs_lt.mpr ⟨by linarith only [inside.1],by linarith only [inside.2,positive]⟩
    · exact mul_pos_of_neg_of_neg neg (sub_neg.mpr inside.2)
  · refine ⟨-1,-1+δ,by linarith only [positive],fun v inside => near v ?_ ?_⟩
    · exact abs_lt.mpr ⟨by linarith only [inside.1,positive],by linarith only [inside.2]⟩
    · exact mul_pos pos (sub_pos.mpr inside.1)

/-- The upper mirror may also cross or lie beyond the right tilted support.
If it intercepts the twenty-five-reflection ray, its one extra reflection
escapes provided the left segment stops at or above height −16K. -/
theorem interval_for_unrestricted_upper_span {ms : Fin 4 → Mirror} {K : ℝ} (higher : 1<K)
    (fits : ∀ j, j≠3 → (ranges j).Fits (ms j)) (far : base (ms 3) K)
    (floor : ∀ z∈(ms 0).closedSegment, -16*K≤z.2)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ route : List (Fin 4), (route=word ∨ route=word++[3]) ∧
      ∃ lo hi : ℝ, lo<hi ∧ ∀ v∈Set.Ioo lo hi, ∃ b,
        ClearPrefix ms ⟨source,(-69/10,v)⟩ route b ∧ (∀ j t, ¬ClosedContact b (ms j) t) ∧
        EscapesWithReflectingTips ms ⟨source,(-69/10,v)⟩ ∧ Escapes ms ⟨source,(-69/10,v)⟩ := by
  have outside := source_clear higher fits far
  have prefixPath := lower_route higher fits far
  by_cases upperHit : ∃ t, ClosedContact terminal.real (ms 3) t
  · obtain ⟨t,contact⟩ := upperHit
    have first : ClosedFirst ms terminal.real 3 t := by
      refine ⟨contact,fun i s earlier other => ?_⟩
      by_cases last : i=3
      · subst i
        exact earlier.ne (closed_contact_time_unique other contact)
      · exact terminal_clear_below fits last s other
    have finalClear := clear_after_upper higher fits far floor contact
    have extension : ∃ c≤1, CountedTipPrefix ms ⟨source,(-69/10,-1)⟩
        (word++[3]) (afterHit terminal.real (ms 3) t) c := by
      by_cases interior : Hit terminal.real (ms 3) t
      · exact ⟨0,by decide,.interior prefixPath first interior⟩
      · exact ⟨1,le_rfl,.tip prefixPath first interior⟩
    obtain ⟨c,few,route⟩ := extension
    exact ⟨word++[3],Or.inr rfl,interval_of_route outside disjoint route few finalClear⟩
  · have clear (i : Fin 4) (t : ℝ) : ¬ClosedContact terminal.real (ms i) t := by
      by_cases last : i=3
      · subst i
        exact fun hit => upperHit ⟨t,hit⟩
      · exact terminal_clear_below fits last t
    exact ⟨word,Or.inl rfl,interval_of_route outside disjoint prefixPath (by decide) clear⟩

/-- The same central launch and a whole open interval escape for any upper
height and span. The left mirror can extend arbitrarily far below the apex.
Every ray in the interval begins with the checked twenty-five reflections. -/
theorem interval_without_left_floor_or_upper_span {ms : Fin 4 → Mirror} {K : ℝ} (higher : 1<K)
    (fits : ∀ j, j≠3 → (ranges j).Fits (ms j)) (far : base (ms 3) K)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    HoldsNear (-1) (fun v => ∃ a, ClearPrefix ms ⟨source,(-69/10,v)⟩ word a ∧
      EscapesWithReflectingTips ms ⟨source,(-69/10,v)⟩ ∧ Escapes ms ⟨source,(-69/10,v)⟩) := by
  have geo : Layout ms (-9) 8 1 K := by
    refine ⟨?_,?_,?_,far,higher⟩
    · simpa [ranges,Face.fits] using (fits 0 (by decide)).line
    · simpa [ranges,Face.fits] using (fits 1 (by decide)).line
    · simpa [ranges,Face.fits] using (fits 2 (by decide)).line
  have rightHigh (z : Point) (hit : z∈(ms 1).closedSegment) : 0≤z.2 := by
    have bound := ((fits 1 (by decide)).limits z hit).1
    have floor : (1/100:ℝ)≤z.2 := by simpa [ranges,Face.coordReal] using bound (1/100) rfl
    linarith only [floor]
  have nearWest (z : Point) (hit : z∈(ms 2).closedSegment) : z.1≤8*1 := by
    have bound := ((fits 2 (by decide)).limits z hit).2
    simpa [ranges,Face.coordReal] using bound 8 rfl
  have path := lower_route higher fits far
  change CountedTipPrefix ms ⟨source,(-69/10,-1)⟩ ((List.replicate 12 [0,2]).flatten++[0]) terminal.real 0 at path
  have fast : 8*terminal.real.direction.2<terminal.real.direction.1 := sub_pos.mp terminal_rightward.2
  have nearby := nearby_departures_below_left (by norm_num) (by norm_num) (by norm_num) geo.left
    (source_clear higher fits far) disjoint path terminal_below_left.1 terminal_below_left.2 terminal_rises fast
  apply nearby.imp
  rintro v ⟨a,prefixPath,onLeft,below,up,east⟩
  have right : 0<sideValue 8 a.origin := by
    dsimp only [sideValue] at onLeft ⊢
    linarith only [onLeft,below]
  have escapes := both_escape_of_fast_eastward_departure geo (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rightHigh nearWest onLeft.ge right up east
  exact ⟨a,prefixPath,ObtuseCapTipHandoff.prepend_closed_prefix
    (clear_prefix_follows_with_tips prefixPath) escapes.1,escape_from_word prefixPath.follows escapes.2⟩

/-- The original height-seven family is a special case of the variable-height result. -/
theorem interval_for_extents {ms : Fin 4 → Mirror} (fits : ∀ j, (ranges j).Fits (ms j))
    (disjoint : ∀ i j, i ≠ j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    HoldsNear (-1) (fun v => ∃ a, ClearPrefix ms ⟨source,(-69/10,v)⟩ word a ∧
      (∀ j t, ¬ClosedContact a (ms j) t) ∧ EscapesWithReflectingTips ms ⟨source,(-69/10,v)⟩ ∧
      Escapes ms ⟨source,(-69/10,v)⟩) := by
  have far : base (ms 3) 7 := (fits 3).line
  have endpoint (z : Point) (hit : z∈(ms 3).closedSegment) : z.1≤(56:ℝ) := by
    have limit := (fits 3).limits z hit
    simpa [ranges,Bounds.containsReal,Face.coordReal] using limit
  exact interval_for_every_upper_height (by norm_num) (fun j _ => fits j) far
    (by simpa only [show (8:ℝ)*7=56 by norm_num] using endpoint) disjoint

theorem layout : Layout mirrors (-9) 8 1 7 := by
  constructor <;> norm_num [mirrors,side,base]

private theorem range_line (i : Fin 4) : (ranges i).face.fits (mirrors i) := by
  rcases index_values i with rfl | rfl | rfl | rfl <;>
    norm_num [Face.fits,ranges,mirrors,side,base]

private theorem concrete_member (i : Fin 4) (z : Point) :
    z ∈ (mirrors i).closedSegment ↔ match i.val with
      | 0 => z.1+9*z.2 = 0 ∧ -1 ≤ z.2 ∧ z.2 ≤ 8
      | 1 => z.1-8*z.2 = 0 ∧ 1/40 ≤ z.2 ∧ z.2 ≤ 8
      | 2 => z.2-1 = 0 ∧ -899/100 ≤ z.1 ∧ z.1 ≤ 799/100
      | _ => z.2-7 = 0 ∧ -6299/100 ≤ z.1 ∧ z.1 ≤ 5599/100 := by
  have iff := in_segment_iff (range_line i) z
  rcases index_values i with rfl | rfl | rfl | rfl <;>
    norm_num [mirrors,ranges,Face.signedReal,Face.coordReal,sideValue,min_def,max_def,sub_neg_eq_add] at iff ⊢ <;>
    exact iff

theorem disjoint : ∀ i j, i ≠ j → Disjoint (mirrors i).closedSegment (mirrors j).closedSegment := by
  intro i j distinct
  apply Set.disjoint_left.mpr
  intro z onI onJ
  have left := (concrete_member i z).mp onI
  have right := (concrete_member j z).mp onJ
  (rcases index_values i with rfl | rfl | rfl | rfl) <;> (rcases index_values j with rfl | rfl | rfl | rfl)
  all_goals try exact distinct rfl
  all_goals norm_num at left right
  all_goals obtain ⟨leftLine,leftLo,leftHi⟩ := left
  all_goals obtain ⟨rightLine,rightLo,rightHi⟩ := right
  all_goals linarith only [leftLine,leftLo,leftHi,rightLine,rightLo,rightHi]

private theorem fits : ∀ i, (ranges i).Fits (mirrors i) := by
  intro i
  refine ⟨range_line i,?_,?_⟩
  · intro z hit
    have inside := (concrete_member i z).mp hit
    rcases index_values i with rfl | rfl | rfl | rfl <;>
      simp [ranges,Bounds.containsReal,Face.coordReal] at inside ⊢
    all_goals first | linarith only [inside.2.1,inside.2.2] | constructor <;> linarith only [inside.2.1,inside.2.2]
  · intro lo hi tag z onLine after before
    apply (concrete_member i z).mpr
    rcases index_values i with rfl | rfl | rfl | rfl <;> norm_num [ranges] at tag
    all_goals obtain ⟨rfl,rfl⟩ := tag
    all_goals norm_num [ranges,Face.coordReal,Face.signedReal,sideValue,sub_neg_eq_add] at onLine after before ⊢
    all_goals exact ⟨onLine,by linarith only [after],by linarith only [before]⟩

theorem concrete_trace : contactTrace mirrors source (-69/10) 26 = word := trace_for_extents fits disjoint

theorem source_in_triangle : 0 < source.2 ∧ source.2 < 1 ∧
    (-9)*source.2 < source.1 ∧ source.1 < 8*source.2 := by norm_num [source]

theorem left_contains_apex : (0,0) ∈ (mirrors 0).closedSegment := by
  apply (concrete_member 0 _).mpr
  norm_num

/-- Even the direct launch sectors of the two tilted mirrors and the
upper horizontal mirror cover the entire circle. -/
theorem every_launch_hits (v : Point) (moving : v ≠ (0,0)) : ∃ i t, Hit ⟨source,v⟩ (mirrors i) t := by
  obtain ⟨x,y⟩ := v
  have sectors : (1980*x+3512*y < 0 ∧ 7020*x+77488*y < 0) ∨
      (0 < 955*x-5288*y ∧ 0 < 7020*x-58512*y) ∨
      (0 < 6020*x+68478*y ∧ 6020*x-50502*y < 0) := by
    by_contra! excluded
    obtain ⟨left,right,far⟩ := excluded
    apply moving
    apply Prod.ext <;> dsimp only <;>
      rcases lt_or_ge (1980*x+3512*y) 0 with a | a <;>
      rcases lt_or_ge 0 (955*x-5288*y) with b | b <;>
      rcases lt_or_ge 0 (6020*x+68478*y) with c | c <;>
      (try have afterLeft := left a) <;> (try have afterRight := right b) <;>
      (try have afterFar := far c) <;> linarith
  let target : Point := (source.1+x,source.2+y)
  have direction : toward source target = (x,y) := by ext <;> simp [target,toward]
  rw [←direction]
  rcases sectors with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · refine ⟨0,(crossing_iff source target (mirrors 0)).mpr ⟨?_,?_⟩⟩
    · apply mul_neg_of_pos_of_neg <;> norm_num [orient,source,target,mirrors] <;> linarith
    · apply mul_pos_of_neg_of_neg
      · norm_num [orient,source,mirrors]
      · norm_num [orient,source,target,mirrors]; linarith
  · refine ⟨1,(crossing_iff source target (mirrors 1)).mpr ⟨?_,?_⟩⟩
    · apply mul_neg_of_neg_of_pos <;> norm_num [orient,source,target,mirrors] <;> linarith
    · apply mul_pos
      · norm_num [orient,source,mirrors]
      · norm_num [orient,source,target,mirrors]; linarith
  · refine ⟨3,(crossing_iff source target (mirrors 3)).mpr ⟨?_,?_⟩⟩
    · apply mul_neg_of_pos_of_neg <;> norm_num [orient,source,target,mirrors] <;> linarith
    · apply mul_pos_of_neg_of_neg
      · norm_num [orient,source,mirrors]
      · norm_num [orient,source,target,mirrors]; linarith

theorem concrete_escape : EscapesWithReflectingTips mirrors ⟨source,(-69/10,-1)⟩ :=
  escape_of_short_contact_trace (by rw [concrete_trace,word_length]; decide)

theorem concrete_interval : HoldsNear (-1) (fun v => ∃ a,
    ClearPrefix mirrors ⟨source,(-69/10,v)⟩ word a ∧ (∀ j t, ¬ClosedContact a (mirrors j) t) ∧
    EscapesWithReflectingTips mirrors ⟨source,(-69/10,v)⟩ ∧ Escapes mirrors ⟨source,(-69/10,v)⟩) :=
  interval_for_extents fits disjoint

#print axioms trace_for_extents
#print axioms interval_for_every_upper_height
#print axioms interval_for_unrestricted_upper_span
#print axioms interval_without_left_floor_or_upper_span
#print axioms interval_for_extents
#print axioms disjoint
#print axioms every_launch_hits
#print axioms concrete_escape
#print axioms concrete_interval

end OMA.S_mo_286155.ObtuseDeepTraceExample
