(* Prints the axioms that the headline results of this directory rest on.
   The expected output is listed in ../README.md. *)

Require fsub_domrange fsub_domrange_pair fsub_domrange_full lowerbound_example examples.

(* F^DR_<:, kernel F<: (Sections 3-5) *)
Print Assumptions fsub_domrange.STLC.fundamental.
Print Assumptions fsub_domrange.STLC.safety.

(* F^DR_<: with pairs, kernel F<: (Section 6) *)
Print Assumptions fsub_domrange_pair.STLC.fundamental.
Print Assumptions fsub_domrange_pair.STLC.safety.

(* F^DR_<: with pairs, full F<: (Figures 1-3 as printed) *)
Print Assumptions fsub_domrange_full.STLC.fundamental.
Print Assumptions fsub_domrange_full.STLC.safety.

(* The map examples (Sections 3.1 and 6.2) *)
Print Assumptions examples.smapHasType.
Print Assumptions examples.dmapHasType.
Print Assumptions examples.map1HasType.
Print Assumptions examples.map2HasType.
Print Assumptions examples.map3HasType.

(* What F^DR_<: adds over F<: *)
Print Assumptions lowerbound_example.client1HasType.
Print Assumptions lowerbound_example.client2HasType.
Print Assumptions lowerbound_example.fsub_bool_not_below_var.
Print Assumptions lowerbound_example.domrange_bool_below_dom.
Print Assumptions lowerbound_example.etaErrHasType.
Print Assumptions lowerbound_example.nestHasType.
