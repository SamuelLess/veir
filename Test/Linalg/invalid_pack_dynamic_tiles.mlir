// RUN: not veir-opt %s 2>&1 | filecheck %s

// VeIR does not support dynamic tiles, which are operands of `linalg.pack`.
"builtin.module"() ({
  "func.func"() <{function_type = (tensor<4x6xi32>, tensor<2x6x2xi32>, i32, i64, index) -> (), sym_name = "main"}> ({
  ^bb0(%u: tensor<4x6xi32>, %p: tensor<2x6x2xi32>, %c: i32, %f: i64, %i: index):
    %0 = "linalg.pack"(%u, %p, %i) <{inner_dims_pos = array<i64: 0>, operandSegmentSizes = array<i32: 1, 1, 0, 1>, static_inner_tiles = array<i64: -9223372036854775808>}> : (tensor<4x6xi32>, tensor<2x6x2xi32>, index) -> tensor<2x6x2xi32>
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: linalg.pack: dynamic inner tiles are not supported
