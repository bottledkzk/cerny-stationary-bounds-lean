// Exhaust the two-letter, two-singular-letter configurations of Appendix A.
// State 0 is x, 1 is y and 2 is s. Remaining states receive BFS discovery labels.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

struct Result {
    std::uint64_t synchronizing;
    int maximum;
    std::uint64_t localFailures, pathFailures;
    bool operator==(const Result&) const = default;
};

class ConfigurationSearch {
public:
    ConfigurationSearch(int states, int configuration)
        : n(states), kind(configuration), count(1 << n), remaining(n, 2),
          letters{std::vector<int>(n), std::vector<int>(n)},
          inverse{std::vector<int>(count), std::vector<int>(count)},
          fibres{std::vector<int>(n), std::vector<int>(n)},
          mass(count), seen(count), queue(count), distance(count) {
        letters[0][0] = 2;
        letters[0][1] = 0;
        letters[1][0] = kind == 2 ? 2 : 0;
        letters[1][1] = kind == 2 ? 0 : 2;
        remaining[0] = kind == 3 ? 1 : 0;
        remaining[1] = 1;
        remaining[2] = kind == 3 ? 0 : 1;
        for (int s = 1; s < count; ++s) {
            int state = std::countr_zero(static_cast<unsigned>(s));
            int weight = state == 0 ? (kind == 3 ? 3 : 1) : (state == 1 ? 1 : 2);
            mass[s] = mass[s & (s - 1)] + weight;
        }
    }

    Result run() {
        complete(4, 3);
        std::cout << n << " " << kind << " " << synchronizing << " " << maximum
                  << " " << localFailures << " " << pathFailures << '\n' << std::flush;
        return {synchronizing, maximum, localFailures, pathFailures};
    }

private:
    int n, kind, count;
    std::vector<int> remaining;
    std::array<std::vector<int>, 2> letters, inverse, fibres;
    std::vector<int> mass;
    std::vector<std::uint64_t> seen;
    std::vector<int> queue, distance;
    std::uint64_t stamp = 0, synchronizing = 0, localFailures = 0, pathFailures = 0;
    int maximum = 0;

    // A newly seen target must use the next free name. An undiscovered source
    // after all discovered sources have been processed cannot be reached.
    void complete(int slot, int discovered) {
        if (slot == 2 * n) {
            check();
            return;
        }
        int state = slot / 2;
        if (state >= discovered) return;
        for (int target = 0; target < std::min(n, discovered + 1); ++target) {
            if (!remaining[target]) continue;
            --remaining[target];
            letters[slot % 2][state] = target;
            complete(slot + 1, discovered + (target == discovered));
            ++remaining[target];
        }
    }

    // Reverse subset BFS from the target sets. Taking the preimage under a
    // letter prepends it to the word. A singleton can grow to Q exactly when
    // the automaton synchronizes.
    int search(int start, int threshold, const std::vector<char>* allowed = nullptr) {
        ++stamp;
        int front = 0, back = 0;
        auto enqueue = [&](int s, int depth) {
            seen[s] = stamp;
            distance[s] = depth;
            queue[back++] = s;
        };
        if (start) {
            enqueue(start, 0);
        } else {
            for (int q = 0; q < n; ++q) enqueue(1 << q, 0);
        }
        while (front < back) {
            int s = queue[front++];
            if (allowed && distance[s] == n) break;
            for (const auto& pre : inverse) {
                int next = pre[s];
                if (seen[next] == stamp) continue;
                if (mass[next] >= threshold && (!allowed || (*allowed)[next]))
                    return distance[s] + 1;
                enqueue(next, distance[s] + 1);
            }
        }
        return -1;
    }

    // Strict mass growth makes the checkpoint graph acyclic. Within a block
    // all subsets, including ones of smaller mass, stay available to the BFS.
    bool compatibleSeed() {
        std::vector<char> good(count);
        good.back() = true;
        int total = mass.back();
        int minimum = kind == 3 ? 4 : 3;
        for (int level = total - 1; level >= minimum; --level) {
            for (int s = 1; s < count - 1; ++s) {
                if (mass[s] == level)
                    good[s] = search(s, std::min(total, level + 2), &good) >= 0;
            }
        }
        for (const auto& row : fibres)
            for (int seed : row)
                if (mass[seed] >= minimum && good[seed]) return true;
        return false;
    }

    void check() {
        for (int b = 0; b < 2; ++b) {
            auto& row = fibres[b];
            std::fill(row.begin(), row.end(), 0);
            for (int q = 0; q < n; ++q) row[letters[b][q]] |= 1 << q;
            if (std::find(row.begin(), row.end(), 0) == row.end()) return;
            for (int s = 1; s < count; ++s) {
                int q = std::countr_zero(static_cast<unsigned>(s));
                inverse[b][s] = inverse[b][s & (s - 1)] | row[q];
            }
        }
        int total = mass.back();
        if (search(0, total) < 0) return;
        ++synchronizing;
        int minimum = kind == 3 ? 4 : 3;
        bool hasSeed = std::any_of(fibres.begin(), fibres.end(), [&](const auto& row) {
            return std::any_of(row.begin(), row.end(), [&](int seed) { return mass[seed] >= minimum; });
        });
        if (!hasSeed) throw std::logic_error("No initial fibre of the required mass");
        bool locallyBounded = true;
        for (int s = 1; s < count - 1; ++s) {
            if (mass[s] < 3) continue;
            int cost = search(s, std::min(total, mass[s] + 2));
            if (cost < 0) throw std::logic_error("Unreachable from a proper nonempty target");
            if (cost > n) locallyBounded = false;
            maximum = std::max(maximum, cost);
        }
        if (!locallyBounded) {
            ++localFailures;
            if (!compatibleSeed()) ++pathFailures;
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 2 || std::string(argv[1]).size() != 1 || *argv[1] < '4' || *argv[1] > '9') {
        std::cerr << "Usage: verify_joint N, with 4 <= N <= 9\n";
        return 2;
    }
    int n = *argv[1] - '0';
    std::cout << "n case synchronizing max_cost local_failures path_failures\n";
    constexpr Result expected[][3] = {
        {{4,3,0,0}, {4,3,0,0}, {4,3,0,0}},
        {{48,4,0,0}, {48,4,0,0}, {43,5,0,0}},
        {{544,6,0,0}, {544,5,0,0}, {564,6,0,0}},
        {{7240,6,0,0}, {7240,6,0,0}, {7061,7,0,0}},
        {{102412,9,9,0}, {102412,7,0,0}, {103516,8,0,0}},
        {{1650208,11,1,0}, {1650208,8,0,0}, {1640187,9,0,0}},
    };
    for (int kind = 1; kind <= 3; ++kind) {
        if (ConfigurationSearch(n, kind).run() != expected[n-4][kind-1]) return 1;
    }
}
