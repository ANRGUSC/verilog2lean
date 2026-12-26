// Descriptions of blocks for the proof. They are not part of any design.
//
// NAME_function: what the block NAME does to each word. This is specification.
// NAME_view: which words are inside, read from the registers of the block. This is only a hint
// for the proof. A wrong view cannot make a wrong contract pass.

module scale_function #(parameter W = 8) (input logic [W-1:0] x, output logic [W+1:0] y);
    assign y = x * 3 + 1;
endmodule

// The second word has not reached the adder yet. The first one needs a step to show if two is low.
module scale_steps_view #(parameter W = 8) (
    input logic one, two, input logic [W+1:0] triple, sum,
    output logic [1:0] count, output logic [W+1:0] word0, word1, output logic steps, output logic rank
);
    assign count = one + two;
    assign word0 = two ? sum : triple + 1;
    assign word1 = triple + 1;
    assign steps = !two;
    assign rank = 0;
endmodule

// No word is inside. A source has rank 1 if the other one would win a contest, and rank 2 if the
// other one is promised the turn and offers nothing, which does not last.
module merge_turns_view(
    input logic last, locked, choice, a_valid, b_valid,
    output logic count, output logic [1:0] rank_a, rank_b
);
    assign count = 0;
    assign rank_a = locked ? (choice ? (b_valid ? 1 : 2) : 0) : !last;
    assign rank_b = locked ? (!choice ? (a_valid ? 1 : 2) : 0) : last;
endmodule
