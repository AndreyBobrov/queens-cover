// The exact search of karta_perebor.cu as a library: up to a few dozen leftovers at a time, every warp of the card works on one of them.
#pragma once
#include <cstdint>
#include <vector>
struct GpOp{ uint16_t it[4]; uint8_t bit[4]; int r,c; float p; };                    // a pair: its row, column and two magnitudes, and its place among the pairs of each
struct GpTask{ int n,hard,items; std::vector<GpOp> op; std::vector<int8_t> av; };   // items: rows, columns, magnitudes to be filled exactly (up to hard), other magnitudes; av: how often each may be used
struct GpHit{ int task; std::vector<uint8_t> pick; };                                // the column of every row
const char*gp_open(int warps,int tasks);                                            // all functions return nullptr or what went wrong
bool gp_fits(const GpTask&);
const char*gp_load(const std::vector<GpTask>&);
const char*gp_batch(uint32_t seed,int runs,int lim,float beta,float jit,std::vector<GpHit>&,long&starts,long&nodes);
