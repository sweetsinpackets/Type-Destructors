(* What F^DR_<: adds over F<:, on top of fsub_domrange.v.

   1. A lower-bounded domain.  The term
        g := /\F <: Bool -> Bool. \f:F. \h:Range F -> Dom F. f (h (f true))
      is well typed ([gHasType]) and usable at two different instantiations
      ([client1HasType] at Bool -> Bool, [client2HasType] at Top -> Bool).
   2. The F<: side.  [stp0] is the projection-free fragment of [stp], with the
      full quantifier rule, so the result also covers kernel F<:.  No closed
      type is below a type variable there ([fsub_no_lower_bound],
      [fsub_bool_not_below_var]), so expanding F <: Bool -> Bool into A -> B
      leaves the goal Bool <: A underivable, whereas Bool <: Dom F is derivable
      ([domrange_bool_below_dom]).  The gap therefore needs a BOUNDED function
      variable.
   3. The boundless fragment, where projections are a convenience: the paper's
      etaErr is typable ([etaErrHasType]) although its inner application can
      never run, and a nested projection Dom (Dom G) is usable as a function
      ([nestHasType]), which a one-level expansion of G cannot even state. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import fsub_domrange.
Import STLC.

(* ---------- a lower-bounded domain ---------- *)

(* g := /\F <: Bool->Bool. \f:F. \h:Range(F)->Dom(F). f (h (f true))
      :  forall F <: Bool -> Bool. F -> (Range(F) -> Dom(F)) -> Range(F)   *)

Definition gFun := ttabs (tabs (tabs (tapp (tvar 0) (tapp (tvar 1) (tapp (tvar 0) ttrue))))).

Definition gFunType' :=
  TFun (TVar 0) (TFun (TFun (TRange (TVar 0)) (TDom (TVar 0))) (TRange (TVar 0))).

Definition gFunType := TAll (TFun TBool TBool) gFunType'.

Lemma gHasType:
  has_type [] [] gFun gFunType.
Proof.
  unfold gFun, gFunType, gFunType'.
  eapply t_tabs; [ | simpl; eauto].
  simpl.
  eapply t_abs; [ | simpl; eauto].
  eapply t_abs; [ | simpl; eauto].
  eapply t_app_dom_range.
  - eapply t_var. simpl. eauto.
  - eapply t_app.
    + eapply t_var. simpl. eauto.
    + eapply t_app_dom_range.
      * eapply t_var. simpl. eauto.
      (* true : Bool <: Dom(F), by s_dom_intro and contravariant congruence *)
      * eapply t_sub. eapply t_true.
        eapply s_trans. eapply s_dom_intro.
        eapply s_dom_congr. eapply s_tvar. simpl. eauto.
        simpl. eauto.
Qed.

(* ---- client 1: F := Bool -> Bool, so Dom(F) = Bool and Range(F) = Bool ---- *)

Definition f1 := tabs (tvar 0).     (* \x. x  : Bool -> Bool *)
Definition h1 := tabs (tvar 0).     (* \b. b  : Bool -> Bool *)

Lemma gAt1: has_type [] [] (ttapp gFun (TFun TBool TBool))
                          (subst gFunType' 0 (TFun TBool TBool)).
Proof.
  eapply t_tapp. eapply gHasType. simpl. eauto. eapply s_refl.
Qed.

Lemma idHasType: has_type [] [] (tabs (tvar 0)) (TFun TBool TBool).
Proof.
  eapply t_abs. eapply t_var. simpl. eauto. simpl. eauto.
Qed.

Lemma h1Coerced:
  has_type [] [] h1 (TFun (TRange (TFun TBool TBool)) (TDom (TFun TBool TBool))).
Proof.
  eapply t_sub. eapply idHasType.
  eapply s_fun. eapply s_range_elim. eapply s_dom_intro.
  simpl. eauto.
Qed.

Lemma client1HasType:
  has_type [] [] (tapp (tapp (ttapp gFun (TFun TBool TBool)) f1) h1) TBool.
Proof.
  eapply t_stp_range with (T1 := TBool).
  eapply t_app. eapply t_app.
  specialize gAt1. intros H. simpl in H. eapply H.
  eapply idHasType. eapply h1Coerced.
Qed.

(* ---- client 2: F := Top -> Bool, so Dom(F) = Top and Range(F) = Bool ---- *)

Definition f2 := tabs ttrue.            (* \x. true    : Top -> Bool          *)
Definition h2 := tabs (tabs (tvar 1)).  (* \b. \z. z   : Bool -> (Bool -> Bool) *)

Lemma gAt2: has_type [] [] (ttapp gFun (TFun TAny TBool))
                          (subst gFunType' 0 (TFun TAny TBool)).
Proof.
  eapply t_tapp. eapply gHasType. simpl. eauto.
  eapply s_fun. eapply s_any. eapply s_refl.
Qed.

Lemma f2HasType: has_type [] [] f2 (TFun TAny TBool).
Proof.
  eapply t_abs. eapply t_true. simpl. eauto.
Qed.

Lemma h2HasType: has_type [] [] h2 (TFun TBool (TFun TBool TBool)).
Proof.
  eapply t_abs. eapply t_abs. eapply t_var. simpl. eauto. simpl. eauto. simpl. eauto.
Qed.

Lemma h2Coerced:
  has_type [] [] h2 (TFun (TRange (TFun TAny TBool)) (TDom (TFun TAny TBool))).
Proof.
  eapply t_sub. eapply h2HasType.
  eapply s_fun. eapply s_range_elim.
  eapply s_trans. eapply s_any. eapply s_dom_intro.
  simpl. eauto.
Qed.

Lemma client2HasType:
  has_type [] [] (tapp (tapp (ttapp gFun (TFun TAny TBool)) f2) h2) TBool.
Proof.
  eapply t_stp_range with (T1 := TAny).
  eapply t_app. eapply t_app.
  specialize gAt2. intros H. simpl in H. eapply H.
  eapply f2HasType. eapply h2Coerced.
Qed.


(* ---------- the Fsub side: no closed type is ever below a type variable ---------- *)

(* The Fsub fragment of [stp], without the projection rules.  The quantifier rule is
   the FULL variant (contravariant bounds), so the result covers kernel Fsub too. *)
Inductive stp0 : kenv -> ty -> ty -> Prop :=
| s0_any: forall J T,
    stp0 J T TAny
| s0_nothing: forall J T,
    stp0 J TBot T
| s0_fun: forall J T1 T2 T3 T4,
    stp0 J T3 T1 ->
    stp0 J T2 T4 ->
    stp0 J (TFun T1 T2) (TFun T3 T4)
| s0_refl : forall J T,
    stp0 J T T
| s0_trans: forall J T1 T2 T3,
    stp0 J T1 T2 ->
    stp0 J T2 T3 ->
    stp0 J T1 T3
| s0_tvar : forall x J T,
    indexr x J = Some T ->
    stp0 J (TVar x) T
| s0_all : forall J U1 U2 T1 T2,
    stp0 J U2 U1 ->
    stp0 (U2 :+: J) T1 T2 ->
    stp0 J (TAll U1 T1) (TAll U2 T2)
.

Definition varOrBot (T : ty) : Prop :=
  match T with
  | TVar _ => True
  | TBot   => True
  | _      => False
  end.

(* Only a variable or Bot is ever below a type variable: an Fsub bound is an upper
   bound, so no type variable can be shown to be a supertype of a closed type. *)
Lemma fsub_no_lower_bound: forall J T1 T2,
    stp0 J T1 T2 -> varOrBot T2 -> varOrBot T1.
Proof.
  intros J T1 T2 H. induction H; simpl; intros; eauto; try contradiction.
Qed.

(* Hence the goal left open by expanding [F <: Bool -> Bool] into [A -> B] is
   underivable in Fsub, for every variable A and every bound it may carry. *)
Corollary fsub_bool_not_below_var: forall J x,
    ~ stp0 J TBool (TVar x).
Proof.
  intros J x H. eapply fsub_no_lower_bound in H. simpl in H. contradiction.
  simpl. exact I.
Qed.

(* By contrast, in Fsub-DR the same goal is derivable for Dom(F) whenever F is
   bounded by an arrow: this is the step that types [f true] inside [g]. *)
Lemma domrange_bool_below_dom: forall J x,
    indexr x J = Some (TFun TBool TBool) ->
    stp J TBool (TDom (TVar x)).
Proof.
  intros. eapply s_trans. eapply s_dom_intro.
  eapply s_dom_congr. eapply s_tvar. eauto.
Qed.


(* The bound on the variable is irrelevant: even with A <: Bool in the context,
   where every *closed* instantiation of A would have to be Bool itself (absent
   TBot), the judgment Bool <: A is still not derivable. *)
Corollary fsub_bool_not_below_var_bounded_by_bool:
    ~ stp0 [TBool] TBool (TVar 0).
Proof.
  eapply fsub_bool_not_below_var.
Qed.

(* And with TBot in the calculus it is not even true semantically: A := Bot
   satisfies A <: Bool, so the bound does not pin A to Bool. *)
Lemma bot_below_bool: stp0 [] TBot TBool.
Proof.
  eapply s0_nothing.
Qed.


(* ================= the boundless fragment ================= *)

(* (1) The paper's etaErr: the boundless eta instantiated at a non-function type
       and applied to a non-function.  Well-typed in F<:-DR; its inner application
       can never fire, since no value has type Dom(Bool). *)
Lemma etaAtBool: has_type [] [] (ttapp etaFun TBool) (subst etaFunType' 0 TBool).
Proof.
  eapply t_tapp. eapply etaHasTypeAny. simpl. eauto. eapply s_any.
Qed.

Lemma etaErrHasType:
  has_type [] [] (tapp (ttapp etaFun TBool) ttrue) (TFun (TDom TBool) (TRange TBool)).
Proof.
  eapply t_app. specialize etaAtBool. intros H. simpl in H. eapply H. eapply t_true.
Qed.

(* ... whereas under the two-variable expansion the argument true would need an
       arrow type, and in Fsub nothing but an arrow, a variable or Bot is below an arrow. *)
Definition funVarBot (T : ty) : Prop :=
  match T with
  | TFun _ _ => True
  | TVar _   => True
  | TBot     => True
  | _        => False
  end.

Lemma fsub_below_arrow: forall J T1 T2,
    stp0 J T1 T2 -> funVarBot T2 -> funVarBot T1.
Proof.
  intros J T1 T2 H. induction H; simpl; intros; eauto; try contradiction.
Qed.

Corollary fsub_bool_not_below_arrow: forall J A B,
    ~ stp0 J TBool (TFun A B).
Proof.
  intros J A B H. eapply fsub_below_arrow in H. simpl in H. contradiction.
  simpl. exact I.
Qed.

(* (2) A nested projection used as a function: x : Dom(G) applied to
       y : Dom(Dom(G)), with G boundless.  The one-level expansion G = A -> B
       cannot even state the type Dom(Dom(G)); the expansion has to recurse,
       G = (A1 -> A2) -> B. *)
Definition nestFun := ttabs (tabs (tabs (tabs (tapp (tvar 1) (tvar 2))))).

Definition nestFunType :=
  TAll TAny (TFun (TVar 0) (TFun (TDom (TVar 0))
                   (TFun (TDom (TDom (TVar 0))) (TRange (TDom (TVar 0)))))).

Lemma nestHasType: has_type [] [] nestFun nestFunType.
Proof.
  unfold nestFun, nestFunType.
  eapply t_tabs; [ | simpl; eauto]. simpl.
  eapply t_abs; [ | simpl; eauto].
  eapply t_abs; [ | simpl; eauto].
  eapply t_abs; [ | simpl; eauto].
  eapply t_app_dom_range; eapply t_var; simpl; eauto.
Qed.

