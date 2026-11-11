// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: %if mlir-min-23 %{ MLIR_INVALID %}

// The packed type of `linalg.unpack` is the one that packing its destination infers.
"builtin.module"() ({
  "func.func"() <{function_type = (tensor<5x6xi32>, tensor<2x6x2xi32>, i32, i64, index) -> (), sym_name = "main"}> ({
  ^bb0(%u: tensor<5x6xi32>, %p: tensor<2x6x2xi32>, %c: i32, %f: i64, %i: index):
    %0 = "linalg.unpack"(%p, %u) <{inner_dims_pos = array<i64: 0>, static_inner_tiles = array<i64: 2>}> : (tensor<2x6x2xi32>, tensor<5x6xi32>) -> tensor<5x6xi32>
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: linalg.unpack: expected #[3, 6, 2] for the packed domain value, got #[2, 6, 2]
