(* mathcomp analysis (c) 2026 Inria and AIST. License: CeCILL-C.              *)
From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat choice sets.

(**md**************************************************************************)
(* # Filters                                                                  *)
(*                                                                            *)
(* The theory of (powerset) filters and tools for manipulating them.          *)
(* This file introduces convergence for filters. It also provides the         *)
(* interface of filtered types for associating a "canonical filter" to each   *)
(* element. And lastly it provides typeclass instances for verifying when     *)
(* a (set_system T) is really a filter in T, as a Filter or Properfilter.     *)
(*                                                                            *)
(* ## Structure of filter                                                     *)
(* ```                                                                        *)
(*              filteredType U == interface type for types whose elements     *)
(*                                represent sets of sets on U                 *)
(*                                These sets are intended to be filters on U  *)
(*                                but this is not enforced yet.               *)
(*                                The HB class is called Filtered.            *)
(*                                It extends Pointed.                         *)
(*                      nbhs p == set of sets associated to p (in a filtered  *)
(*                                type)                                       *)
(*             pfilteredType U == a pointed and filtered type                 *)
(*                     hasNbhs == factory for filteredType                    *)
(*                    nbhsType == type of a structure that has a set system   *)
(*                                of neighborhoods associated to each point   *)
(*                   pnbhsType == same has nbhsType for pointed types         *)
(*                     continuous f == f is continuous w.r.t the topology     *)
(*             isSubNbhs V S U == interface that states the continuity of val *)
(*                                for U which has a subChoiceType and a       *)
(*                                nbhsType                                    *)
(*             subNbhsType V S == structure that extends a                    *)
(*                                subChoiceType/nbhsType with the isSubNbhs   *)
(*                                interface                                   *)
(*                                The HB class is SubNbhs.                    *)
(*            filterI_iter F n == nth stage of recursively building the       *)
(*                                filter of finite intersections of F         *)
(*          open_finI_from D f == set of \bigcap_(i in E) f i where E is a    *)
(*                                a finite subset of D                        *)
(* ```                                                                        *)
(*                                                                            *)
(* We endow several standard types with the structure of filter, e.g.:        *)
(* - products `(X1 * X2)%type`                                                *)
(* - matrices `'M[X]_(m, n)`                                                  *)
(* - natural numbers `nat`                                                    *)
(*                                                                            *)
(* ## Theory of filters                                                       *)
(* ```                                                                        *)
(*                  filter_from D B == set of the supersets of the elements   *)
(*                                     of the family of sets B whose indices  *)
(*                                     are in the domain D                    *)
(*                                     This is a filter if (B_i)_(i in D)     *)
(*                                     forms a filter base.                   *)
(*                  filter_prod F G == product of the filters F and G         *)
(*                        F `=>` G <-> G is included in F                     *)
(*                                     F and G are sets of sets.              *)
(*                              \oo == "eventually" filter on nat: set of     *)
(*                                     predicates on natural numbers that are *)
(*                                     eventually true                        *)
(*                         F --> G <-> the canonical filter associated to G   *)
(*                                     is included in the canonical filter    *)
(*                                     associated to F                        *)
(*                            lim F == limit of the canonical filter          *)
(*                                     associated with F if there is such a   *)
(*                                     limit, i.e., an element l such that    *)
(*                                     the canonical filter associated to l   *)
(*                                     is a subset of F                       *)
(*                     [lim F in T] == limit of the canonical filter          *)
(*                                     associated to F in T where T has type  *)
(*                                     filteredType U                         *)
(*                    [cvg F in T] <-> the canonical filter associated to F   *)
(*                                     converges in T                         *)
(*                           cvg F <-> same as [cvg F in T] where T is        *)
(*                                     inferred from the type of the          *)
(*                                     canonical filter associated to F       *)
(*                         Filter F == type class proving that the set of     *)
(*                                     sets F is a filter                     *)
(*                   ProperFilter F == type class proving that the set of     *)
(*                                     sets F is a proper filter              *)
(*                    UltraFilter F == type class proving that the set of     *)
(*                                     sets F is an ultrafilter               *)
(*                      filter_on T == interface type for sets of sets on T   *)
(*                                     that are filters                       *)
(*                  FilterType F FF == packs the set of sets F with the proof *)
(*                                     FF of Filter F to build a filter_on T  *)
(*                                     structure                              *)
(*                     pfilter_on T == interface type for sets of sets on T   *)
(*                                     that are proper filters                *)
(*                 PFilterPack F FF == packs the set of sets F with the proof *)
(*                                     FF of ProperFilter F to build a        *)
(*                                     pfilter_on T structure                 *)
(*                         fmap f F == image of the filter F by the function  *)
(*                                     f                                      *)
(*                     E @[x --> F] == image of the canonical filter          *)
(*                                     associated to F by the function        *)
(*                                     (fun x => E)                           *)
(*                            f @ F == image of the canonical filter          *)
(*                                     associated to F by the function f      *)
(*                        fmapi f F == image of the filter F by the relation  *)
(*                                     f                                      *)
(*                    E `@[x --> F] == image of the canonical filter          *)
(*                                     associated to F by the relation        *)
(*                                     (fun x => E)                           *)
(*                           f `@ F == image of the canonical filter          *)
(*                                     associated to F by the relation f      *)
(*                       globally A == filter of the sets containing A        *)
(*                @frechet_filter T := [set S : set T | finite_set (~` S)]    *)
(*                                     a.k.a. cofinite filter                 *)
(*                       within D F == restriction of the filter F to the     *)
(*                                     domain D                               *)
(*               principal_filter x == filter containing every superset of x  *)
(*            principal_filter_type == alias for choice types with principal  *)
(*                                     filters                                *)
(*                subset_filter F D == similar to within D F, but with        *)
(*                                     dependent types                        *)
(*           powerset_filter_from F == the filter of downward closed subsets  *)
(*                                     of F.                                  *)
(*                                     Enables use of near notation to pick   *)
(*                                     suitably small members of F            *)
(*                      in_filter F == interface type for the sets that       *)
(*                                     belong to the set of sets F            *)
(*                      InFilter FP == packs a set P with a proof of F P to   *)
(*                                     build a in_filter F structure          *)
(* ```                                                                        *)
(*                                                                            *)
(* ## Near notations and tactics                                              *)
(* The purpose of the near notations and tactics is to make the manipulation  *)
(* of filters easier. Instead of proving $F\; G$, one can prove $G\; x$ for   *)
(* $x$ "near F", i.e., for x such that H x for H arbitrarily precise as long  *)
(* as $F\; H$. The near tactics allow for a delayed introduction of $H$:      *)
(* $H$ is introduced as an existential variable and progressively             *)
(* instantiated during the proof process.                                     *)
(*                                                                            *)
(* ### Notations                                                              *)
(* ```                                                                        *)
(*                      {near F, P} == the property P holds near the          *)
(*                                     canonical filter associated to F       *)
(*                                     P must have the form forall x, Q x.    *)
(*                                     Equivalent to F Q.                     *)
(*                                     Prefer this notation when P is an      *)
(*                                     existing statement to be relativised   *)
(*                                     (i.e., has its own definition).        *)
(*          \forall x \near F, P x <-> F (fun x => P x).                      *)
(*                                     Prefer this notation when the          *)
(*                                     statement forall x, P x does not stand *)
(*                                     alone.                                 *)
(*                  {near F & G, P} == same as {near H, P}, where H is the    *)
(*                                     product of the filters F and G         *)
(*   \forall x \near F & y \near G, P x y := {near F & G, forall x y, P x y}  *)
(*     \forall x & y \near F, P x y == same as before, with G = F             *)
(*                     x \is_near F == x belongs to a set P : in_filter F     *)
(* ```                                                                        *)
(*                                                                            *)
(* ### Tactics                                                                *)
(* - `near=> x` introduces x.                                                 *)
(*   On the goal `\forall x \near F, G x`, introduces the variable `x` and an *)
(*   "existential", and an unaccessible hypothesis `?H x` and asks the user   *)
(*   to prove `(G x)` in this context.                                        *)
(*   Under the hood, it delays the proof of `F ?H` and waits for `near: x`.   *)
(*   Also exists under the form `near=> x y`.                                 *)
(* - `near: x` discharges x.                                                  *)
(*   On the goal `H_i x`, and where `x \is_near F`, it asks the user to prove *)
(*   that `\forall x \near F, H_i x`, provided that `H_i x` does not depend   *)
(*   on variables introduced after `x`.                                       *)
(*   Under the hood, it refines by intersection the existential variable `?H` *)
(*   attached to `x`, computes the intersection with `F`, and asks the user   *)
(*   to prove `F H_i`, right now.                                             *)
(* - `end_near` should be used to close remaining existentials trivially.     *)
(* - `near F => x` poses a variable near `F`, where `F` is a proper filter.   *)
(*   It adds to the context a variable `x` that `\is_near F`, i.e., one may   *)
(*   assume `H x` for any `H` in `F`. This new variable `x` can be dealt with *)
(*   using `near: x`, as for variables introduced by `near=>`.                *)
(* - `near do tac` does `near=> x; tac; near: x` where `x` is a fresh         *)
(*   variable                                                                 *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* Making sure that [Program] does not automatically introduce *)
#[global,export] Obligation Tactic := idtac.

Local Open Scope near_scope.

Reserved Notation "{ 'near' x , P }" (at level 0, format "{ 'near'  x ,  P }").
Reserved Notation "'\forall' x '\near' x_0 , P"
  (at level 10, x name, P at level 200,
   format "'\forall'  x  '\near'  x_0 ,  P").
Reserved Notation "{ 'near' x & y , P }"
  (at level 0, format "{ 'near'  x  &  y ,  P }").
Reserved Notation "'\forall' x '\near' x_0 & y '\near' y_0 , P"
  (at level 10, x name, y name, P at level 200,
   format "'\forall'  x  '\near'  x_0  &  y  '\near'  y_0 ,  P").
Reserved Notation "'\forall' x & y '\near' z , P"
  (at level 10, x name, y name, P at level 200,
   format "'\forall'  x  &  y  '\near'  z ,  P").
Reserved Notation "F `=>` G" (at level 70, format "F  `=>`  G").
Reserved Notation "F --> G" (at level 70, format "F  -->  G").
Reserved Notation "[ 'lim' F 'in' T ]" (format "[ 'lim'  F  'in'  T ]").
Reserved Notation "[ 'cvg' F 'in' T ]" (format "[ 'cvg'  F  'in'  T ]").
Reserved Notation "x \is_near F" (at level 10, format "x  \is_near  F").
#[warnings="-postfix-notation-not-level-1"]
Reserved Notation "E @[ x --> F ]"
  (at level 60, x name, format "E  @[ x  -->  F ]").
  #[warnings="-postfix-notation-not-level-1"]
Reserved Notation "E @[ x \oo ]"
  (at level 60, x name, format "E  @[ x  \oo ]").
Reserved Notation "f @ F" (at level 60, format "f  @  F").
#[warnings="-postfix-notation-not-level-1"]
Reserved Notation "E `@[ x --> F ]"
  (at level 60, x name, format "E  `@[ x  -->  F ]").
Reserved Notation "f `@ F" (at level 60, format "f  `@  F").

(** Filters *)

HB.mixin Record isFilter {T} (F : set_system T) := {
  filterT : F setT ;
  filterI : setI_closed F ;
  filterS : forall P Q : set T, P `<=` Q -> F P -> F Q
}.

#[short(type="filterType")]
HB.structure Definition Filter (T : Type) :=
  { F of isFilter T F }.
Arguments filterT {T F} : rename.
Arguments filterI {T F P Q} : rename.
Arguments filterS {T F P Q} : rename.
Definition Filter_sort_fun {T} : filterType T -> (set T -> Prop)
  := @Filter.sort T.
#[reversible]
Coercion Filter_sort_fun : filterType >-> Funclass.

Lemma is_filterP {T} (F : filterType T) : isFilter.axioms_ T F.
Proof. by constructor; [exact: filterT| exact: @filterI | exact: @filterS]. Qed.
Hint Resolve is_filterP : core.

HB.mixin Record Filter_isProper {T} (F : set_system T) := {
  (* changed from analysis : `~ F set0` breaks constructivity, and
  in particular `have_near`. *)
  filter_not_empty : forall P, F P -> exists x, P x;
}.

#[short(type="properFilterType")]
HB.structure Definition ProperFilter (T : Type) :=
  { F of Filter T F & Filter_isProper T F }.
Arguments filter_not_empty {T} F {_} : rename.
Definition ProperFilter_sort_fun {T} : properFilterType T -> (set T -> Prop)
  := @ProperFilter.sort T.
#[reversible]
Coercion ProperFilter_sort_fun : properFilterType >-> Funclass.

HB.factory Record isProperFilter {T} (F : set_system T) := {
  filterT : F setT ;
  filterI : setI_closed F ;
  filterS : forall P Q : set T, P `<=` Q -> F P -> F Q ;
  filter_not_empty : forall P, F P -> exists x, P x
}.
HB.builders Context T F & isProperFilter T F.

HB.instance Definition _ := isFilter.Build T F filterT filterI filterS.
HB.instance Definition _ := Filter_isProper.Build T F filter_not_empty.

HB.end.

Lemma is_proper_filterP {T} (F : properFilterType T) :
  isProperFilter.axioms_ T F.
Proof.
by constructor; [
  exact:filterT |
  exact:@filterI |
  exact:@filterS |
  exact:filter_not_empty].
Qed.
Hint Resolve is_proper_filterP : core.

Section filter_setT.
Context (T : Type).

#[refine]
Let filter_setT := isFilter.Build T [set: set T] _ _ _.
Proof. all: by []. Qed.

HB.instance Definition _ := filter_setT.
End filter_setT.

Lemma filterP_strong T (F : filterType T) (P : set T) :
  (exists Q : set T, exists FQ : F Q, forall x : T, Q x -> P x) <-> F P.
Proof.
split; last by exists P.
by move=> [Q [FQ QP]]; apply: (filterS QP).
Qed.

Lemma filter_not_empty_ex {T : Type} (F : set_system T) :
  (forall P, F P -> exists x, P x) -> ~ F set0.
Proof. by move=> /(_ set0) ex /ex []. Qed.

Inductive filter_spec {T} (F : set_system T) : set_system T -> Type :=
| IsFilterType (ax : Filter.axioms_ F) : filter_spec F (Filter.Pack ax).

Lemma filterP {T} (F : set_system T) :
  isFilter.axioms_ T F -> filter_spec F F.
Proof.
move=> FA.
pose G : filterType T := HB.pack F FA.
by have {2}-> : F = G.
Qed.

Inductive pfilter_spec {T} (F : set_system T) : set_system T -> Type :=
| IsProperFilterType (ax : ProperFilter.axioms_ F) :
    pfilter_spec F (ProperFilter.Pack ax).

Lemma filter_proper_filterP {T} {F : filterType T} :
  (forall P, F P -> exists x, P x) ->
  pfilter_spec F F.
Proof.
move=> FP.
have FB := Filter_isProper.Build T F FP.
pose G : properFilterType T := HB.pack (Filter.sort F) FB.
by have {2}-> : F = G :> set_system T by [].
Qed.

Lemma proper_filter_ex {T} {F : set_system T} :
  isFilter.axioms_ _ F ->
  (forall P, F P -> exists x, P x) ->
  isProperFilter.axioms_ _ F.
Proof. by case/filterP => [?] /filter_proper_filterP[]. Qed.

#[deprecated(since="mathcomp 2.8.0", use=proper_filter_ex)]
Notation Build_ProperFilter_ex := proper_filter_ex.

Lemma proper_filterP {T} {F : set_system T} :
  isProperFilter.axioms_ T F -> pfilter_spec F F.
Proof.
move=> FA.
pose G : properFilterType T := HB.pack F FA.
by have {2}-> : F = G.
Qed.

(* TODO *)
(* HB.instance Definition _ T := isFiltered.Build T (filter_on T) (@filter T). 

Lemma nbhs_filter_onE T (F : filter_on T) : nbhs F = nbhs (filter F).
Proof. by []. Qed.
Definition nbhs_simpl := (@nbhs_simpl, @nbhs_filter_onE).

Lemma near_filter_onE T (F : filter_on T) (P : set T) :
  (\forall x \near F, P x) = \forall x \near filter F, P x.
Proof. by []. Qed.
Definition near_simpl := (@near_simpl, @near_filter_onE).


Lemma filter_nbhsT {T : Type} (F : set_system T) :
   Filter F -> nbhs F setT.
Proof. by move=> FF; apply: filterT. Qed.
#[global] Hint Resolve filter_nbhsT : core.

Lemma nearT {T : Type} (F : set_system T) : Filter F -> \forall _ \near F, True.
Proof. by move=> FF; apply: filterT. Qed.
#[global] Hint Resolve nearT : core.

Definition Build_ProperFilter_ex {T : Type} (F : set_system T)
  (filter_ex : forall P, F P -> exists x, P x)
  (FF : Filter F) :=
  Build_ProperFilter filter_ex FF. *)

HB.mixin Record isPreFiltered U T := {
  nbhs : T -> set_system U
}.

(* N.B. We removed choice from this structure because it prevents `set_system`
  to be filtered, which breaks `near_acc`. *)
#[short(type="preFilteredType")]
HB.structure Definition PreFiltered (U : Type) := { T of isPreFiltered U T }.
Arguments nbhs {_ T} _ : simpl never, rename.

HB.structure Definition ChoicePreFiltered (U : Type) :=
  { T of Choice T & PreFiltered U T }.

HB.structure Definition PointedPreFiltered (U : Type) :=
  { T of Pointed T & PreFiltered U T }.

HB.mixin Record PreFiltered_isFiltered U T & PreFiltered U T := {
  nbhs_filterP : forall x : T, isFilter.axioms_ _ (nbhs x)
}.

#[short(type="filteredType")]
HB.structure Definition Filtered (U : Type) :=
  { T of PreFiltered U T & PreFiltered_isFiltered U T }.

HB.structure Definition ChoiceFiltered (U : Type) :=
  { T of Choice T & Filtered U T }.

#[short(type="pfilteredType")]
HB.structure Definition PointedFiltered (U : Type) :=
  { T of Pointed T & Filtered U T }.

HB.factory Record isFiltered U T := {
  nbhs : T -> filterType U
}.
HB.builders Context U T & isFiltered U T.

HB.instance Definition _ := isPreFiltered.Build U T nbhs.

Let nbhs_pfilterP x : isFilter.axioms_ _ (nbhs x).
Proof. by []. Qed.

HB.instance Definition _ := PreFiltered_isFiltered.Build U T nbhs_pfilterP.

HB.end.

HB.mixin Record Filtered_isProperFiltered U T & Filtered U T := {
  nbhs_pfilterP : forall (x : T) (A : set U),
    nbhs x A -> (exists y, A y)
}.

#[short(type="properFilteredType")]
HB.structure Definition ProperFiltered (U : Type) :=
  { T of Filtered U T & Filtered_isProperFiltered U T }.

HB.structure Definition ChoiceProperFiltered (U : Type) :=
  { T of Choice T & ProperFiltered U T }.

#[short(type="pProperfilteredType")]
HB.structure Definition PointedProperFiltered (U : Type) :=
  { T of Pointed T & ProperFiltered U T }.

HB.factory Record isProperFiltered U T := {
  nbhs : T -> properFilterType U
}.
HB.builders Context U T & isProperFiltered U T.

HB.instance Definition _ := isFiltered.Build U T nbhs.

#[refine]
Let nbhs_pfiltered := Filtered_isProperFiltered.Build U T _.
Proof. by move=> ?; exact: filter_not_empty. Qed.

HB.instance Definition _ := nbhs_pfiltered.

HB.end.

Section nbhs_filtered.
Context U (T : filteredType U).

Let nbhs_filter (x : T) : isFilter.axioms_ U (nbhs x).
Proof. by case: (nbhs_filterP x). Qed.

HB.instance Definition _ x := nbhs_filter x.

End nbhs_filtered.

Section nbhs_pfiltered.
Context U (T : properFilteredType U).

#[refine]
Let nbhs_pfilter (x : T) := Filter_isProper.Build _ (nbhs x) _.
Proof. exact: nbhs_pfilterP. Qed.

HB.instance Definition _ x := nbhs_pfilter x.

End nbhs_pfiltered.

HB.instance Definition _ T := isPreFiltered.Build T (set_system T) id.
HB.instance Definition _ T :=
  isFiltered.Build T (filterType T) (@Filter.sort T).
HB.instance Definition _ T :=
  isProperFiltered.Build T (properFilterType T) (@ProperFilter.sort T).

(* Marker mixin to distinguish Nbhs from PreFiltered for HB *)
HB.mixin Record selfFiltered T := {}.

HB.factory Record hasPreNbhs T := { nbhs : T -> set_system T }.
HB.builders Context T & hasPreNbhs T.
  HB.instance Definition _ := isPreFiltered.Build T T nbhs.
  #[warnings="-HB.no-new-instance"]
  HB.instance Definition _ := selfFiltered.Build T.
HB.end.

#[short(type="preNbhsType")]
HB.structure Definition PreNbhs := { T of Choice T & hasPreNbhs T }.

#[short(type="nbhsType")]
HB.structure Definition Nbhs := { T of PreNbhs T & ProperFiltered T T }.

#[short(type="pnbhsType")]
HB.structure Definition PointedNbhs := { T of Pointed T & Nbhs T }.

HB.factory Record hasNbhs T := { nbhs : T -> properFilterType T }.
HB.builders Context T & hasNbhs T.
  HB.instance Definition _ := hasPreNbhs.Build T nbhs.
  HB.instance Definition _ := isProperFiltered.Build T T nbhs.
HB.end.

Definition filter_from {I T : Type} (D : set I) (B : I -> set T) :
  set_system T := [set P | exists2 i, D i & B i `<=` P].

Definition filter_prod {T U : Type}
  (F : set_system T) (G : set_system U) : set_system (T * U) :=
  filter_from (fun P => F P.1 /\ G P.2) (fun P => P.1 `*` P.2).

Section filter_prod_filter.
Context {T U} (F : filterType T) (G : filterType U).

#[refine]
Let filter_prod_filter := isFilter.Build _ (filter_prod F G) _ _ _.
Proof.
- by exists (setT, setT) => //=; split; exact: filterT.
- move=> A B [[A1 A2] /= [FA1 FA2] A12A] [[B1 B2] /= [GB1 GB2] B12B].
  exists (A1 `&` B1, A2 `&` B2) => /=; first by split; apply: filterI.
  move=> [x y] /= [[? ?] [? ?]].
  by split; [ apply: A12A | apply:B12B ].
- move=> P Q PQ [[P1 P2] /= [FP1 GP2] P12P].
  by exists (P1, P2) => //=; apply: subset_trans PQ.
Qed.

HB.instance Definition _ := filter_prod_filter.

End filter_prod_filter.

Section filter_prod_pfilter.
Context {T U} (F : properFilterType T) (G : properFilterType U).

Let filter_not_empty P : filter_prod F G P -> exists x, P x.
Proof.
move=> [[A B] /= [] /filter_not_empty[a Aa] /filter_not_empty[b Bb] ABP].
by exists (a, b); apply: ABP.
Qed.

HB.instance Definition _ := Filter_isProper.Build _ _ filter_not_empty.

End filter_prod_pfilter.

Section Near.

Local Notation "{ 'all1' P }" := (forall x, P x : Prop) (at level 0).
Local Notation "{ 'all2' P }" := (forall x y, P x y : Prop) (at level 0).
Local Notation "{ 'all3' P }" := (forall x y z, P x y z: Prop) (at level 0).
Local Notation ph := (phantom _).

Definition prop_near1 {X} {fX : preFilteredType X} (x : fX)
   P (phP : ph {all1 P}) := nbhs x P.

Definition prop_near2 {X X'} {fX : preFilteredType X} {fX' : preFilteredType X'}
  (x : fX) (x' : fX') := fun P & ph {all2 P} =>
  filter_prod (nbhs x) (nbhs x') (fun x => P x.1 x.2).

End Near.

Notation "{ 'near' x , P }" := (@prop_near1 _ _ x _ (inPhantom P)) : type_scope.
Notation "'\forall' x '\near' x_0 , P" := {near x_0, forall x, P} : type_scope.
Notation "{ 'near' x & y , P }" :=
  (@prop_near2 _ _ _ _ x y _ (inPhantom P)) : type_scope.
Notation "'\forall' x '\near' x_0 & y '\near' y_0 , P" :=
  {near x_0 & y_0, forall x y, P} : type_scope.
Notation "'\forall' x & y '\near' z , P" :=
  {near z & z, forall x y, P} : type_scope.
Arguments prop_near1 : simpl never.
Arguments prop_near2 : simpl never.

Lemma nearE {T} {F : set_system T} (P : set T) :
  (\forall x \near F, P x) = F P.
Proof. by []. Qed.

Lemma nbhs_filterE {T : Type} (F : set_system T) : nbhs F = F.
Proof. by []. Qed.

Module Export NbhsFilter.
Definition nbhs_simpl := (@nbhs_filterE).
End NbhsFilter.

Definition cvg_to {T : Type} (F G : set_system T) := G `<=` F.
Notation "F `=>` G" := (cvg_to F G) : near_scope.

Lemma cvg_refl T (F : set_system T) : F `=>` F. Proof. exact. Qed.
Arguments cvg_refl {T F}.
#[global] Hint Resolve cvg_refl : core.

Lemma cvg_trans T (G F H : set_system T) :
  (F `=>` G) -> (G `=>` H) -> (F `=>` H).
Proof. by move=> FG GH P /GH /FG. Qed.

Notation "F --> G" := (cvg_to (nbhs F) (nbhs G)) : near_scope.
Definition type_of_filter {T} (F : set_system T) := T.

(* :TODO: ultimately nat could be replaced by any lattice *)
Definition eventually := filter_from setT (fun N => [set n | (N <= n)%N]).
Notation "'\oo'" := eventually : near_scope.

Section eventually_filter.

#[refine]
Let eventually_filter := isProperFilter.Build nat \oo _ _ _ _.
Proof.
- by exists 0.
- move=> A B [m _ mA] [n _ nB].
  exists (m + n) => // k mnk; split.
  + exact/mA/(leq_trans _ mnk)/leq_addr.
  + exact/nB/(leq_trans _ mnk)/leq_addl.
- move=> P Q PQ [n _ nP].
  by exists n => // k nk; apply/PQ/nP.
- by move=> P [n _ nP]; exists n; apply: nP => /=.
Qed.

HB.instance Definition _ := eventually_filter.

End eventually_filter.

Lemma nbhs_infty_ge N : \forall n \near \oo, (N <= n)%N.
Proof. by exists N. Qed.

Hint Resolve nbhs_infty_ge : core.

Section FilteredTheory.

HB.instance Definition _ X1 X2
    (Z1 : preFilteredType X1) (Z2 : preFilteredType X2) :=
  isPreFiltered.Build (X1 * X2)%type (Z1 * Z2)%type
    (fun x => filter_prod (nbhs x.1) (nbhs x.2)).

HB.instance Definition _ X1 X2 (Z1 : filteredType X1) (Z2 : filteredType X2) :=
  isFiltered.Build (X1 * X2)%type (Z1 * Z2)%type
    (fun x => filter_prod (nbhs x.1) (nbhs x.2)).

HB.instance Definition _ (X1 X2 : preNbhsType)  :=
  selfFiltered.Build (X1 * X2)%type.

Lemma cvg_prod T {U U' V V' : preFilteredType T}
    (x : U) (l : U') (y : V) (k : V') :
  x --> l -> y --> k -> (x, y) --> (l, k).
Proof.
move=> xl yk X [[X1 X2] /= [HX1 HX2] H]; exists (X1, X2) => //=.
split; [exact: xl | exact: yk].
Qed.

End FilteredTheory.

Lemma nbhs_nearE {U} {T : preFilteredType U} (x : T) (P : set U) :
  nbhs x P = \forall x0 \near x, P x0.
Proof. by []. Qed.

Lemma near_nbhs {U} {T : preFilteredType U} (x : T) (P : set U) :
  (\forall x \near nbhs x, P x) = (\forall x0 \near x, P x0).
Proof. by []. Qed.

Lemma near2_curry {U V} (F : set_system U) (G : set_system V) (P : U -> set V) :
  {near F & G, forall x y, P x y} = {near (F, G), forall x, P x.1 x.2}.
Proof. by []. Qed.

Lemma filter_of_nearI (X : Type) (fX : preFilteredType X)
  (x : fX) : forall P,
  nbhs x P = @prop_near1 X fX x P (inPhantom (forall x, P x)).
Proof. by []. Qed.

Lemma near_filter {T} {F : filterType T} (P : set T) :
  (\forall x \near F, P x) = (\forall x \near (F :> set_system _), P x).
Proof. by []. Qed.

Module Export NearNbhs.
Definition near_simpl := (@near_nbhs, filter_of_nearI, @near_filter).
End NearNbhs.

(* Near Tactic *)

Record in_filter T (F : set_system T) := InFilter {
  prop_in_filter_proj : T -> Prop;
  prop_in_filterP_proj : F prop_in_filter_proj
}.
(* add ball x e as a canonical instance of nbhs x *)

Module Type PropInFilterSig.
Axiom t : forall (T : Type) (F : set_system T), in_filter F -> T -> Prop.
Axiom tE : t = prop_in_filter_proj.
End PropInFilterSig.
Module PropInFilter : PropInFilterSig.
Definition t := prop_in_filter_proj.
Lemma tE : t = prop_in_filter_proj. Proof. by []. Qed.
End PropInFilter.
(* Coercion PropInFilter.t : in_filter >-> Funclass. *)
Notation prop_of := PropInFilter.t.
Definition prop_ofE := PropInFilter.tE.
Notation "x \is_near F" := (@PropInFilter.t _ F _ x).
Definition is_nearE := prop_ofE.

Lemma prop_ofP T F (iF : @in_filter T F) : F (prop_of iF).
Proof. by rewrite prop_ofE; apply: prop_in_filterP_proj. Qed.

Definition in_filterT T (F : filterType T) : @in_filter T F :=
  InFilter (filterT).
Canonical in_filterI T (F : filterType T) (P Q : @in_filter T F) :=
  InFilter (filterI (prop_in_filterP_proj P) (prop_in_filterP_proj Q)).

Lemma filter_near_of T (F : filterType T) (P : @in_filter T F) (Q : set T) :
  (forall x, prop_of P x -> Q x) -> F Q.
Proof. by move: P => [P FP]; rewrite prop_ofE /= => /filterS; apply. Qed.

Fact near_key : unit. Proof. exact. Qed.

Lemma mark_near (P : Prop) : locked_with near_key P -> P.
Proof. by rewrite unlock. Qed.

Lemma near_acc T (F : filterType T) (P : @in_filter T F) (Q : set T)
   (FQ : \forall x \near F, Q x) :
   locked_with near_key (forall x, prop_of (in_filterI P (InFilter FQ)) x -> Q x).
Proof. by rewrite unlock => x /=; rewrite !prop_ofE /= => -[Px]. Qed.

Lemma near_skip_subproof T (F : filterType T) (P Q : @in_filter T F)
    (G : set T) :
  locked_with near_key (forall x, prop_of P x -> G x) ->
  locked_with near_key (forall x, prop_of (in_filterI P Q) x -> G x).
Proof.
rewrite !unlock => FG x /=; rewrite !prop_ofE /= => -[Px Qx].
by have /= := FG x; apply; rewrite prop_ofE.
Qed.

Tactic Notation "near=>" ident(x) := apply: filter_near_of => x ?.

Ltac just_discharge_near x :=
  tryif match goal with Hx : x \is_near _ |- _ => move: (x) (Hx); apply: mark_near end
        then idtac else fail "the variable" x "is not a ""near"" variable".
Ltac near_skip :=
  match goal with |- locked_with near_key (forall _, @PropInFilter.t _ _ ?P _ -> _) =>
    tryif is_evar P then fail "nothing to skip" else apply: near_skip_subproof end.

Tactic Notation "near:" ident(x) :=
  just_discharge_near x;
  tryif do ![apply: near_acc; first shelve|near_skip]
  then idtac
  else fail "the goal depends on variables introduced after" x.

Ltac under_near i tac := near=> i; tac; near: i.
Tactic Notation "near=>" ident(i) "do" tactic3(tac) := under_near i ltac:(tac).
Tactic Notation "near=>" ident(i) "do" "[" tactic4(tac) "]" := near=> i do tac.
Tactic Notation "near" "do" tactic3(tac) :=
  let i := fresh "i" in under_near i ltac:(tac).
Tactic Notation "near" "do" "[" tactic4(tac) "]" := near do tac.

Ltac end_near := do ?exact: in_filterT.

Ltac done :=
  trivial; hnf; intros; solve
   [ do ![solve [trivial | apply: sym_equal; trivial]
         | discriminate | contradiction | split]
   | match goal with H : ~ _ |- _ => solve [case H; trivial] end
   | match goal with |- ?x \is_near _ => near: x; apply: prop_ofP end ].

Lemma have_near (U : Type) (fT : properFilteredType U) (x : fT) (P : Prop) :
  (\forall x \near x, P) -> P.
Proof. by case/filter_not_empty. Qed.
Arguments have_near {U fT} x.

Tactic Notation "near" constr(F) "=>" ident(x) :=
  apply: (have_near F); near=> x.

Lemma near T (F : set_system T) P (FP : F P) (x : T)
  (Px : prop_of (InFilter FP) x) : P x.
Proof. by move: Px; rewrite prop_ofE. Qed.
Arguments near {T F P} FP x Px.

Lemma nearW {T : Type} {F : filterType T} (P : T -> Prop) :
  (forall x, P x) -> (\forall x \near F, P x).
Proof. by move=> FP; apply: filterS filterT. Qed.

Lemma filterE {T : Type} {F : filterType T} :
  forall P : set T, (forall x, P x) -> F P.
Proof. exact: nearW. Qed.

Lemma filter_app (T : Type) (F : filterType T) :
  forall P Q : set T, F (fun x => P x -> Q x) -> F P -> F Q.
Proof.
by move=> P Q subPQ FP; near=> x do suff: P x.
Unshelve. all: by end_near. Qed.

Lemma filter_app2 (T : Type) (F : filterType T) :
  forall P Q R : set T,  F (fun x => P x -> Q x -> R x) ->
  F P -> F Q -> F R.
Proof. by move=> ??? PQR FP; apply: filter_app; apply: filter_app FP. Qed.

Lemma filter_app3 (T : Type) (F : filterType T) :
  forall P Q R S : set T, F (fun x => P x -> Q x -> R x -> S x) ->
  F P -> F Q -> F R -> F S.
Proof. by move=> ???? PQR FP; apply: filter_app2; apply: filter_app FP. Qed.

Lemma filterS2 (T : Type) (F : filterType T) :
  forall P Q R : set T, (forall x, P x -> Q x -> R x) ->
  F P -> F Q -> F R.
Proof. by move=> ????; apply: filter_app2; apply: filterE. Qed.

Lemma filterS3 (T : Type) (F : filterType T) :
  forall P Q R S : set T, (forall x, P x -> Q x -> R x -> S x) ->
  F P -> F Q -> F R -> F S.
Proof. by move=> ?????; apply: filter_app3; apply: filterE. Qed.

Lemma filter_const {T : Type} {F : properFilterType T} (P : Prop) :
  F (fun=> P) -> P.
Proof. by case/filter_not_empty. Qed.

Lemma in_filter_from {I T : Type} (D : set I) (B : I -> set T) (i : I) :
  D i -> filter_from D B (B i).
Proof. by exists i. Qed.

Lemma in_nearW {T : Type} (F : filterType T) (P : T -> Prop) (S : set T) :
  F S -> (forall x, S x -> P x) -> \forall x \near F, P x.
Proof. by move=> FS SP; apply: (filterS SP). Qed.

Lemma near_andP {T} (F : filterType T) (b1 b2 : T -> Prop) :
  (\forall x \near F, b1 x /\ b2 x) <->
    (\forall x \near F, b1 x) /\ (\forall x \near F, b2 x).
Proof.
split=> [H|[H1 H2]]; first by split; apply: filterS H => ? [].
by apply: filterS2 H1 H2.
Qed.

Lemma nearP_dep {T U} {F : filterType T} {G : filterType U}
    (P : T -> U -> Prop) :
  (\forall x \near F & y \near G, P x y) ->
  \forall x \near F, \forall y \near G, P x y.
Proof.
move=> [[Q R] [/=FQ GR]] QRP.
by apply: filterS FQ => x Q1x; apply: filterS GR => y Q2y; apply: (QRP (_, _)).
Qed.

Lemma filter2P T U (F : filterType T) (G : filterType U)
    (P : set (T * U)) :
  (exists2 Q : set T * set U, F Q.1 /\ G Q.2
     & forall (x : T) (y : U), Q.1 x -> Q.2 y -> P (x, y))
   <-> \forall x \near (F, G), P x.
Proof.
split=> [][[A B] /=[FA GB] ABP]; exists (A, B) => //=.
  by move=> [a b] [/=Aa Bb]; apply: ABP.
by move=> a b Aa Bb; apply: (ABP (_, _)).
Qed.

Lemma filter_ex2 {T U} (F : properFilterType T) (G : properFilterType U)
    (P : set T) (Q : set U) :
  F P -> G Q -> exists x : T, exists2 y : U, P x & Q y.
Proof.
by move=> /filter_not_empty[x Px] /filter_not_empty[y Qy]; exists x, y.
Qed.
Arguments filter_ex2 {T U F G _ _}.

Lemma filter_fromP {I T : Type} (D : set I) (B : I -> set T)
    (F : filterType T) :
  F `=>` filter_from D B <-> forall i, D i -> F (B i).
Proof.
split; first by move=> FB i ?; apply/FB/in_filter_from.
by move=> FB P [i Di BjP]; apply: (filterS BjP); apply: FB.
Qed.

Lemma filter_fromTP {I T : Type} (B : I -> set T) (F : filterType T) :
  F `=>` filter_from setT B <-> forall i, F (B i).
Proof.
apply: (iff_trans (filter_fromP _ _ _)).
by split=> [P i|P i _]; apply: P.
Qed.

Lemma filter_from_filter {I T : Type} (D : set I) (B : I -> set T) :
  (exists i : I, D i) ->
  (forall i j, D i -> D j -> exists2 k, D k & B k `<=` B i `&` B j) ->
  isFilter.axioms_ _ (filter_from D B).
Proof.
move=> Dne Binter; constructor.
- by case: Dne => [i0 Di0]; exists i0.
- move=> P Q [i Di BiP] [j Dj BjQ]; have [k Dk BkPQ]:= Binter _ _ Di Dj.
  by exists k => // x /BkPQ [/BiP ? /BjQ].
- by move=> P Q subPQ [i Di BiP]; exists i => //; apply: subset_trans subPQ.
Qed.

Lemma filter_fromT_filter {I T : Type} (B : I -> set T) :
  (exists _ : I, True) ->
  (forall i j, exists k, B k `<=` B i `&` B j) ->
  isFilter.axioms_ _ (filter_from setT B).
Proof.
move=> exI BI; apply: filter_from_filter => //.
by move=> i j _ _; have [k] := BI i j; exists k.
Qed.

Lemma filter_from_proper {I T : Type} (D : set I) (B : I -> set T) :
  isFilter.axioms_ _ (filter_from D B) ->
  (forall i, D i -> B i !=set0) ->
  isProperFilter.axioms_ _ (filter_from D B).
Proof.
move/proper_filter_ex => /[swap] BN0; apply=> P [i Di BiP].
by have [x Bix] := BN0 _ Di; exists x; apply: BiP.
Qed.

Lemma near_prod_nears (P : nat -> nat -> Prop) :
  (\forall i & j \near \oo, P i j) ->
  \forall i \near \oo, \forall j \near \oo, P i j.
Proof.
move=> [[A B]/= [hA hB] AB].
apply: (filterS _ hA) => i Ai.
apply: (filterS _ hB) => k Bk.
exact: (AB (i, k) (conj Ai Bk)).
Qed.

(** Limits expressed with filters *)

Definition fmap {T U : Type} (f : T -> U) (F : set_system T) : set_system U :=
  [set P | F (f @^-1` P)].
Arguments fmap _ _ _ _ _ /.

Lemma fmapE {U V : Type} (f : U -> V)
  (F : set_system U) (P : set V) : fmap f F P = F (f @^-1` P).
Proof. by []. Qed.

Notation "E @[ x --> F ]" :=
  (fmap (fun x => E) (nbhs F)) : near_scope.
Notation "E @[ x \oo ]" :=
  (fmap (fun x => E) \oo) : near_scope.
Notation "f @ F" := (fmap f (nbhs F)) : near_scope.

Section fmap_filter.
Context T U (f : T -> U) (F : filterType T).

#[refine]
Let fmap_filter := isFilter.Build U (f @ F) _ _ _.
Proof.
- exact: filterT.
- by move=> ??; exact: filterI.
- by move=> P Q PQ; apply: filterS => ?/PQ.
Qed.

HB.instance Definition _ := fmap_filter.

End fmap_filter.

Section fmap_pfilter.
Context T U (f : T -> U) (F : properFilterType T).

#[refine]
Let fmap_pfilter := Filter_isProper.Build U (f @ F) _.
Proof. by move=> ? /filter_not_empty[x ?]; exists (f x). Qed.

HB.instance Definition _ := fmap_pfilter.

End fmap_pfilter.

Lemma cvg_id T (F : set_system T) : x @[x --> F] --> F.
Proof. exact. Qed.
Arguments cvg_id {T F}.

Lemma fmap_comp {A B C} (f : B -> C) (g : A -> B) (F : filterType A) :
  (f \o g)%FUN @ F = f @ (g @ F).
Proof. by []. Qed.

Lemma appfilter U V (f : U -> V) (F : set_system U) :
  f @ F = [set P : set _ | \forall x \near F, P (f x)].
Proof. by []. Qed.

Lemma cvg_app U V (F G : set_system U) (f : U -> V) :
  F --> G -> f @ F --> f @ G.
Proof. by move=> FG P /=; exact: FG. Qed.
Arguments cvg_app {U V F G} _.

Lemma cvg_comp T U V (f : T -> U) (g : U -> V)
  (F : set_system T) (G : set_system U) (H : set_system V) :
  f @ F `=>` G -> g @ G `=>` H -> g \o f @ F `=>` H.
Proof. by move=> fFG gGH; apply: cvg_trans gGH => P /fFG. Qed.
Arguments cvg_comp {T U V} f g {F G H}.

Lemma near_eq_cvg {T U} {F : filterType T} (f g : T -> U) :
  {near F, f =1 g} -> g @ F `=>` f @ F.
Proof. by move=> eq_fg P /=; apply: filterS2 eq_fg => x /= <-. Qed.

Lemma cvg_near_const (T U : Type) (f : T -> U)
    (F : filterType T) (G : properFilterType U) :
  (\forall y \near G, \forall x \near F, f x = y) -> f @ F --> G.
Proof.
move=> fFG P /= GP; rewrite !near_simpl; apply: (have_near G).
by apply: filter_app fFG; near do apply: filterS => x /= ->.
Unshelve. all: by end_near. Qed.

Definition continuous_at (T U : preNbhsType) (x : T) (f : T -> U) :=
  (f%function @ x --> f%function x).
Notation continuous f := (forall x, continuous_at x f).

Lemma continuous_comp (R S T : preNbhsType) (f : R -> S) (g : S -> T) x :
  {for x, continuous f} -> {for (f x), continuous g} ->
  {for x, continuous (g \o f)}.
Proof. exact: cvg_comp. Qed.

HB.mixin Record isSubPreNbhs
  (V : preNbhsType) (S : pred V) U & SubChoice V S U & PreNbhs U := {
  continuous_valE : continuous (val : U -> V)
}.

Module isSubNbhs.
#[deprecated(since="mathcomp 2.7.0",use=isSubPreNbhs.Build)]
Notation Build V S U := (isSubPreNbhs.Build V S U).
End isSubNbhs.

#[short(type="subPreNbhsType")]
HB.structure Definition SubPreNbhs (V : preNbhsType) (S : pred V) :=
  { U of SubChoice V S U & PreNbhs U & isSubPreNbhs V S U }.

#[short(type="subNbhsType")]
HB.structure Definition SubNbhs (V : nbhsType) (S : pred V) :=
  { U of Nbhs U & SubPreNbhs V S U }.

Lemma near_fun (T T' : preNbhsType) (f : T -> T') (x : T) (P : T' -> Prop) :
    {for x, continuous f} ->
  (\forall y \near f x, P y) -> (\forall x0 \near x, P (f x0)).
Proof. exact. Qed.
Arguments near_fun {T T'} f x.

(* globally filter *)

Definition globally {T : Type} (A : set T) : set_system T :=
   [set P : set T | forall x, A x -> P x].
Arguments globally {T} A _ /.

Lemma globally0 {T : Type} (A : set T) : globally set0 A. Proof. by []. Qed.

Section globally_filter.
Context {T} (A : set T).

#[refine]
Let globally_filter := isFilter.Build _ (globally A) _ _ _.
Proof.
- by [].
- by move=> P Q AP AQ x Ax; split; [apply: AP|apply: AQ].
- by move=> P Q PQ AP x /AP /PQ.
Qed.

HB.instance Definition _ := globally_filter.

End globally_filter.

Lemma globally_properfilter {T : Type} (A : set T) a :
  A a -> isProperFilter.axioms_ _ (globally A).
Proof.
by move=> Aa; apply: proper_filter_ex => // P PA; exists a; apply: PA.
Qed.

(** Specific filters *)

(** Filters for pairs *)

Lemma filter_prod1 {T U} {F : set_system T} {G : filterType U}
    (P : set T) :
  (\forall x \near F, P x) -> \forall x \near F & _ \near G, P x.
Proof.
by move=> FP; exists (P, setT)=> //= [|[?? []//]]; split=> //; exact: filterT.
Qed.

Lemma filter_prod2 {T U} {F : filterType T} {G : set_system U}
    (P : set U) :
  (\forall y \near G, P y) -> \forall _ \near F & y \near G, P y.
Proof.
by move=> FP; exists (setT, P)=> //= [|[?? []//]]; split=> //; exact: filterT.
Qed.

Program Definition in_filter_prod {T U} {F : set_system T} {G : set_system U}
  (P : in_filter F) (Q : in_filter G) : in_filter (filter_prod F G) :=
  @InFilter _ _ (fun x => prop_of P x.1 /\ prop_of Q x.2) _.
Next Obligation.
move=> T U F G P Q.
by exists (prop_of P, prop_of Q) => //=; split; exact: prop_ofP.
Qed.

Lemma near_pair {T U} {F : filterType T} {G : filterType U}
    (P : in_filter F) (Q : in_filter G) x :
  prop_of P x.1 -> prop_of Q x.2 -> prop_of (in_filter_prod P Q) x.
Proof. by case: x=> x y; do ?rewrite prop_ofE/=. Qed.

Lemma cvg_fst {T U F} {G : filterType U} : (@fst T U) @ filter_prod F G --> F.
Proof. by move=> P; exact: filter_prod1. Qed.

Lemma cvg_snd {T U} {F : filterType T} {G} : (@snd T U) @ filter_prod F G --> G.
Proof. by move=> P; exact: filter_prod2. Qed.

Lemma near_map {T U} (f : T -> U) (F : set_system T) (P : set U) :
  (\forall y \near f @ F, P y) = (\forall x \near F, P (f x)).
Proof. by []. Qed.

Lemma filter_pair_set (T T' : Type) (F : filterType T) (F' : filterType T') :
   forall (P : set T) (P' : set T') (Q : set (T * T')),
   (forall x x', P x -> P' x' -> Q (x, x')) -> F P /\ F' P' ->
   filter_prod F F' Q.
Proof.
by move=> P P' Q PQ [FP FP'];
   near=> x do [have := PQ x.1 x.2; rewrite -surjective_pairing; apply];
   [apply: cvg_fst | apply: cvg_snd].
Unshelve. all: by end_near. Qed.

Lemma filter_pair_near_of (T T' : Type)
    (F : filterType T) (F' : filterType T') :
  forall (P : @in_filter T F) (P' : @in_filter T' F') (Q : set (T * T')),
  (forall x x', prop_of P x -> prop_of P' x' -> Q (x, x')) ->
  filter_prod F F' Q.
Proof.
move=> [P FP] [P' FP'] Q PQ; rewrite prop_ofE in FP FP' PQ.
by exists (P, P') => //= -[t t'] [] /=; exact: PQ.
Qed.

Tactic Notation "near=>" ident(x) ident(y) :=
  (apply: filter_pair_near_of => x y ? ?).
Tactic Notation "near" constr(F) "=>" ident(x) ident(y) :=
  apply: (have_near F); near=> x y.

Lemma cvg_pair {T U V} {F : filterType T} {G : filterType U} {H : filterType V}
    (f : T -> U) (g : T -> V) :
  f @ F --> G -> g @ F --> H ->
  (f x, g x) @[x --> F] --> (G, H).
Proof.
move=> fFG gFH P; rewrite !near_simpl => -[[A B] /=[GA HB] ABP]; near=> x.
by apply: ABP; split=> //=; near: x; [apply: fFG|apply: gFH].
Unshelve. all: by end_near. Qed.

Lemma cvg_comp2 {T U V W}
    {F : filterType T} {G : filterType U} {H : filterType V} {I : set_system W}
    (f : T -> U) (g : T -> V) (h : U -> V -> W) :
  f @ F --> G -> g @ F --> H ->
  h (fst x) (snd x) @[x --> (G, H)] --> I ->
  h (f x) (g x) @[x --> F] --> I.
Proof. by move=> fFG gFH hGHI P /= IP; apply: cvg_pair (hGHI _ IP). Qed.
Arguments cvg_comp2 {T U V W F G H I f g h} _ _ _.
Definition cvg_to_comp_2 := @cvg_comp2.

(** Restriction of a filter to a domain *)

Section within.
Context {T : Type}.
Implicit Types (D : set T) (F : set_system T).

Definition within D F : set_system T := [set P | {near F, D `<=` P}].
Arguments within : simpl never.

Lemma near_withinE D F (P : set T) :
  (\forall x \near within D F, P x) = {near F, D `<=` P}.
Proof. by []. Qed.

Lemma withinT (F : filterType T) D : within D F D.
Proof. by rewrite /within/=; apply: filterE. Qed.

Lemma near_withinT (F : filterType T) D : \forall x \near within D F, D x.
Proof. exact: withinT. Qed.

Lemma cvg_within {F : filterType T} D : within D F --> F.
Proof. by move=> P; apply: filterS. Qed.

End within.

Lemma cvg_to_withinP (T U : Type) {F : filterType T} {G : filterType U}
    (f : T -> U) (A : set U) :
  (f @ F --> within A G) <-> (f @ F --> G /\ \forall x \near F, A (f x)).
Proof.
split.
- move=> fFAG; split.
  + exact/(cvg_trans fFAG)/cvg_within.
  + by apply/fFAG; exact: withinT.
- move=> [+ fA] B => /[apply]; rewrite nbhs_simpl.
  by apply: filterS2 fA => t ?; exact.
Unshelve. all: by end_near. Qed.

Section within_filter.
Context T (D : set T) (F : filterType T).

#[refine]
Let within_filter := isFilter.Build T (within D F) _ _ _.
Proof.
- exact: filterE.
- by move=> P Q/=; apply: filterS2 => x DP DQ Dx; split; [exact: DP|exact: DQ].
- by move=> P Q subPQ; apply: filterS => x DP /DP /subPQ.
Qed.

HB.instance Definition _ := within_filter.

End within_filter.

Lemma within_cvg_to_within {T U : Type} {F : filterType T} {G : filterType U}
    (f : T -> U) (A : set T) (B : set U) :
  (\forall x \near F, A x -> B (f x)) -> f @ F --> G ->
  f @ within A F --> within B G.
Proof.
move=> near_hom fFG; apply/cvg_to_withinP; split=> //.
by apply: cvg_trans fFG; apply: cvg_app; exact: cvg_within.
Qed.

Definition subset_filter {T} (F : set_system T) (D : set T) :=
  [set P : set {x | D x} | F [set x | forall Dx : D x, P (exist _ x Dx)]].
Arguments subset_filter {T} F D _.

Section subset_filter_filter.
Context {T} (F : filterType T) (D : set T).

#[refine]
Let subset_filter_filter := isFilter.Build _ (subset_filter F D) _ _ _.
Proof.
- exact: filterE.
- by move=> P Q /=; exact: filterS2.
- by move=> P Q subPQ; apply: filterS => R PD Dx; apply: subPQ.
Qed.

HB.instance Definition _ := subset_filter_filter.

End subset_filter_filter.

(* For using near on sets in a filter *)
Section NearSet.
Context {Y : Type} (F : properFilterType Y).

Definition powerset_filter_from : set_system (set Y) := filter_from
  [set M | [/\ M `<=` F,
    (forall E1 E2, M E1 -> F E2 -> E2 `<=` E1 -> M E2) & M !=set0 ] ]
  id.

Let powerset_filter_from_filter :
  isProperFilter.axioms_ _ powerset_filter_from.
Proof.
apply: filter_from_proper => [|? [] //].
apply: filter_from_filter.
  by exists F; split => //; exists setT; exact: filterT.
move=> M N /= [entM subM [M0 MM0]] [entN subN [N0 NN0]].
exists [set E | exists P Q, [/\ M P, N Q & E `<=>` P `&` Q] ]; first split.
- move=> ? [? [? [? ? [] _ /filterS]]]; apply.
  by apply: filterI; [exact: entM | exact: entN].
- move=> ? E2 [P [Q [MP MQ [] E1subPQ PQsubE1]]] entE2 E2subE1; exists E2, E2.
  split.
  + by apply: (subM _ _ MP) => // ? /E2subE1/E1subPQ; apply: subIsetl.
  + by apply: (subN _ _ MQ) => // ? /E2subE1/E1subPQ; apply: subIsetr.
  by split=> [|? []].
- exists (M0 `&` N0), M0, N0; split=> //; split; apply: subset_refl.
- move=> E /= [P [Q [MP MQ [EPQ PQE]]]]; have entPQ : F (P `&` Q).
    by apply: filterI; [exact: entM | exact: entN].
  split.
    apply: (subM _ _ MP); first exact: filterS entPQ.
    by apply: (subset_trans EPQ); apply: subIsetl.
  apply: (subN _ _ MQ); first exact: filterS entPQ.
  by apply: (subset_trans EPQ); apply: subIsetr.
Qed.

HB.instance Definition _ := powerset_filter_from_filter.

Lemma near_small_set : \forall E \near powerset_filter_from, F E.
Proof. by exists F => //; split => //; exists setT; exact: filterT. Qed.

Lemma small_set_sub (E : set Y) : F E ->
  \forall E' \near powerset_filter_from, E' `<=` E.
Proof.
move=> entE; exists [set E' | F E' /\ E' `<=` E]; last by move=> ? [].
split; [by move=> E' [] | | by exists E; split].
by move=> E1 E2 [] ? subE ? ?; split => //; exact: subset_trans subE.
Qed.

Lemma near_powerset_filter_fromP (P : set Y -> Prop) :
  (forall A B, A `<=` B -> P B -> P A) ->
  (\forall U \near powerset_filter_from, P U) <-> exists2 U, F U & P U.
Proof.
move=> Psub; split=> [[M [FM ? [U MU]]] MsubP|[U FU PU]].
  by exists U; [exact: FM | exact: MsubP].
exists [set V | F V /\ V `<=` U]; last by move=> V [_] /Psub; exact.
split=> [E [] //| |]; last by exists U; split.
by move=> E1 E2 [F1 E1U F2 E2subE1]; split => //; exact: subset_trans E1U.
Qed.

Lemma powerset_filter_fromP C :
  F C -> powerset_filter_from [set W | F W /\ W `<=` C].
Proof.
move=> FC; exists [set W | F W /\ W `<=` C] => //; split; first by move=> ? [].
  by move=> A B [_ AC] FB /subset_trans/(_ AC).
by exists C; split.
Qed.

End NearSet.

Lemma near_powerset_map {T U : Type} (f : T -> U) (F : properFilterType T)
    (P : set_system U) :
  (\forall y \near powerset_filter_from (f x @[x --> F]), P y) ->
  (\forall y \near powerset_filter_from F, P (f @` y)).
Proof.
move=> [] G /= [Gf Gs [D GD GP]].
have /= := Gf _ GD => FfD.
near=> M; apply: GP; apply: (Gs D) => //.
  apply: filterS; first exact: preimage_image.
  exact: (near (near_small_set _) M).
have : M `<=` f @^-1` D by exact: (near (small_set_sub FfD) M).
by move/image_subset/subset_trans; apply; exact: image_preimage_subset.
Unshelve. all: by end_near. Qed.

Section PrincipalFilters.

Definition principal_filter {X : Type} (x : X) : set_system X :=
  globally [set x].

Let principal_filter_proper {X : Type} (x : X) :
  isProperFilter.axioms_ _ (principal_filter x).
Proof. exact: globally_properfilter. Qed.

HB.instance Definition _ {X} (x : X) := principal_filter_proper x.

(** we introducing an alias for pointed types with principal filters *)
Definition principal_filter_type (P : Type) : Type := P.
HB.instance Definition _ (P : choiceType) :=
  Choice.copy (principal_filter_type P) P.
HB.instance Definition _ (P : choiceType) :=
  hasNbhs.Build (principal_filter_type P) principal_filter.
HB.instance Definition _ (P : pointedType) :=
  Pointed.on (principal_filter_type P).

Lemma principal_filterP {X} (x : X) (W : set X) : principal_filter x W <-> W x.
Proof. by split=> [|? ? ->]; [exact|]. Qed.

HB.instance Definition _ := hasNbhs.Build bool principal_filter.

End PrincipalFilters.
