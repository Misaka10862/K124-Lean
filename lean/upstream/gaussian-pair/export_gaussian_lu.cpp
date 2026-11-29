// Generate a reproducible LU witness for the exact Gaussian test uE - B3.
// Lean checks the witness independently over ZMod H.
#include <chrono>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

#include <gmpxx.h>
#include <omp.h>

using Integer = mpz_class;
using Matrix = std::vector<Integer>;

Integer read_integer(const std::filesystem::path& path) {
    std::ifstream input(path);
    Integer result;
    if (!(input >> result)) {
        throw std::runtime_error("cannot read integer from " + path.string());
    }
    return result;
}

void write_matrix(const Matrix& matrix, int order, const std::filesystem::path& path) {
    std::ofstream output(path);
    output << order << '\n';
    for (int row = 0; row < order; ++row) {
        for (int col = 0; col < order; ++col) {
            if (col != 0) {
                output << ' ';
            }
            output << matrix[row * order + col];
        }
        output << '\n';
    }
    if (!output) {
        throw std::runtime_error("cannot write matrix to " + path.string());
    }
}

int main(int argc, char** argv) {
    if (argc != 7) {
        std::cerr << "usage: export_gaussian_lu E B3 modulus expected_residue output_dir threads\n";
        return 2;
    }
    try {
        std::ifstream evaluation(argv[1]), action(argv[2]);
        int order = 0;
        int action_order = 0;
        if (!(evaluation >> order) || !(action >> action_order) ||
            order != 1240 || action_order != order) {
            throw std::runtime_error("expected two matrices of order 1240");
        }
        const Integer modulus = read_integer(argv[3]);
        const Integer expected = read_integer(argv[4]);
        if (modulus <= 1) {
            throw std::runtime_error("modulus must exceed one");
        }
        const std::filesystem::path directory(argv[5]);
        std::filesystem::create_directories(directory);
        omp_set_num_threads(std::stoi(argv[6]));

        const Integer q = 3;
        Integer shift, scale;
        mpz_pow_ui(shift.get_mpz_t(), q.get_mpz_t(), 248);
        mpz_pow_ui(scale.get_mpz_t(), q.get_mpz_t(), 122);
        shift += 2 * scale + 1;
        Matrix upper(order * order), lower(order * order);
        for (Integer& out : upper) {
            Integer e, b;
            if (!(evaluation >> e) || !(action >> b)) {
                throw std::runtime_error("matrix input ended before the final entry");
            }
            out = shift * e - b;
            mpz_mod(out.get_mpz_t(), out.get_mpz_t(), modulus.get_mpz_t());
        }

        std::vector<int> permutation(order);
        std::iota(permutation.begin(), permutation.end(), 0);
        Integer determinant = 1;
        Integer inverse;
        bool failed = false;
        bool odd = false;
        const auto start = std::chrono::steady_clock::now();

        #pragma omp parallel
        {
            Integer multiple;
            Integer reduced;
            for (int col = 0; col < order; ++col) {
                #pragma omp single
                {
                    if (!failed) {
                        int pivot = col;
                        Integer gcd;
                        while (pivot < order) {
                            const Integer& entry = upper[pivot * order + col];
                            mpz_gcd(gcd.get_mpz_t(), entry.get_mpz_t(), modulus.get_mpz_t());
                            if (gcd == 1) {
                                break;
                            }
                            ++pivot;
                        }
                        failed = pivot == order;
                        if (!failed) {
                            if (pivot != col) {
                                std::swap(permutation[pivot], permutation[col]);
                                for (int j = 0; j < order; ++j) {
                                    std::swap(upper[pivot * order + j], upper[col * order + j]);
                                    std::swap(lower[pivot * order + j], lower[col * order + j]);
                                }
                                odd = !odd;
                            }
                            lower[col * order + col] = 1;
                            const Integer& diagonal = upper[col * order + col];
                            determinant *= diagonal;
                            mpz_mod(determinant.get_mpz_t(), determinant.get_mpz_t(), modulus.get_mpz_t());
                            failed = !mpz_invert(inverse.get_mpz_t(), diagonal.get_mpz_t(), modulus.get_mpz_t());
                        }
                    }
                }
                #pragma omp for schedule(static)
                for (int row = col + 1; row < order; ++row) {
                    if (!failed) {
                        multiple = upper[row * order + col] * inverse;
                        mpz_mod(multiple.get_mpz_t(), multiple.get_mpz_t(), modulus.get_mpz_t());
                        lower[row * order + col] = multiple;
                        upper[row * order + col] = 0;
                        if (multiple != 0) {
                            for (int j = col + 1; j < order; ++j) {
                                Integer& entry = upper[row * order + j];
                                reduced = entry;
                                mpz_submul(reduced.get_mpz_t(), multiple.get_mpz_t(),
                                           upper[col * order + j].get_mpz_t());
                                mpz_mod(entry.get_mpz_t(), reduced.get_mpz_t(), modulus.get_mpz_t());
                            }
                        }
                    }
                }
                #pragma omp single
                {
                    if ((col + 1) % 200 == 0 || col + 1 == order) {
                        const auto elapsed = std::chrono::duration<double>(
                            std::chrono::steady_clock::now() - start);
                        std::cerr << "pivots " << col + 1 << '/' << order
                                  << " (" << elapsed.count() << " seconds)\n";
                    }
                }
            }
        }

        if (failed) {
            throw std::runtime_error("no unit pivot was available");
        }
        if (odd) {
            determinant = -determinant;
        }
        mpz_mod(determinant.get_mpz_t(), determinant.get_mpz_t(), modulus.get_mpz_t());
        if (determinant != expected) {
            throw std::runtime_error("determinant disagrees with the recomputed residue");
        }

        write_matrix(lower, order, directory / "lower.txt");
        write_matrix(upper, order, directory / "upper.txt");
        std::ofstream perm_out(directory / "permutation.txt");
        for (const int row : permutation) {
            perm_out << row << '\n';
        }
        if (!perm_out) {
            throw std::runtime_error("could not write the row permutation");
        }
        std::cerr << "GAUSSIAN_LU_DATA_OK\n";
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
